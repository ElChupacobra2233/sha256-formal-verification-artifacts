#!/usr/bin/env python3
"""Independent Z3 BitVec(32) + empirical fips_ref verifier for SHA-256 Matching-with-Precomputations (MwP) Bicliques.

Enforces exact step-level MwP accounting:
  C_total = 2^(256 - d_B - d_R + c_cond) * (
      C_bc
      + 2^d_B * (R_pre_fwd / R)
      + 2^d_R * (R_pre_bwd / R)
      + 2^(d_B + d_R) * ((R_recomp_fwd + R_recomp_bwd) / R)
      + 2^(d_B + d_R - m) * (R_fp / R)
  ) < 2^256

The false-match term assumes an unrelated pair agrees on the m-bit match with
probability 2^-m. The per-bit Z3 checks establish that each bit can vary while
the other bits stay fixed. The match frequency remains a model assumption.

Every skipped round or half-round step in R_recomp_fwd / R_recomp_bwd MUST be proved
invariant to the opposite color inside the exact cone of influence of the matching
word/bits v via Z3 BitVec(32) UNSAT AND empirically verified against verifiers/fips_ref.py.
"""

from __future__ import annotations

import argparse
import glob
import json
import math
import random
import re
import sys
from pathlib import Path
from typing import Any

import z3

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import fips_ref  # noqa: E402

MASK32 = 0xFFFFFFFF
STATE_WORDS = ("A", "B", "C", "D", "E", "F", "G", "H")
Z3_TIMEOUT_MS = 20000

# The published release inventory is independent of the directory contents.
RELEASE_CERTIFICATES = {
    f"v3_mwp_{tag}_r{rounds}.json": (mode, rounds)
    for tag, mode, round_counts in (
        ("sc", "splice_and_cut", (42, 43, 44, 45, 46, 48, 50, 52, 54, 56, 60, 64)),
        ("std", "standard_iv", (42, 43, 44, 45, 46, 48, 50, 52)),
    )
    for rounds in round_counts
}

FWD_STEP_COSTS: dict[str, float] = {
    "skip": 0.0,
    "E_only": 0.5,
    "A_via_T2": 0.5,
    "A_only": 1.0,
    "full": 1.0,
}

BWD_STEP_COSTS: dict[str, float] = {
    "skip": 0.0,
    "D_only": 0.5,
    "H_via_T1": 0.5,
    "full": 1.0,
}

_SAFE_TOKEN_RE = re.compile(
    r"^[\s,0-9a-fA-FxX_A-Za-z\[\]\(\)\+\-\*\&\|\^\~\<\>]+$"
)
_REF_RE = re.compile(r"\b([ABCDEFGHW])\[(\d+)\]")


def _new_solver() -> z3.Solver:
    s = z3.Solver()
    s.set("timeout", Z3_TIMEOUT_MS)
    return s


def _parse_mask(val: int | str) -> int:
    if isinstance(val, str):
        return int(val, 0) & MASK32
    return int(val) & MASK32


def _bv_rotr(x: z3.BitVecRef, n: int) -> z3.BitVecRef:
    return z3.RotateRight(x, n)


def _bv_ch(e: z3.BitVecRef, f: z3.BitVecRef, g: z3.BitVecRef) -> z3.BitVecRef:
    return (e & f) ^ ((~e) & g)


def _bv_maj(a: z3.BitVecRef, b: z3.BitVecRef, c: z3.BitVecRef) -> z3.BitVecRef:
    return (a & b) ^ (a & c) ^ (b & c)


def _bv_big_sigma0(x: z3.BitVecRef) -> z3.BitVecRef:
    return _bv_rotr(x, 2) ^ _bv_rotr(x, 13) ^ _bv_rotr(x, 22)


def _bv_big_sigma1(x: z3.BitVecRef) -> z3.BitVecRef:
    return _bv_rotr(x, 6) ^ _bv_rotr(x, 11) ^ _bv_rotr(x, 25)


def _bv_small_sigma0(x: z3.BitVecRef) -> z3.BitVecRef:
    return _bv_rotr(x, 7) ^ _bv_rotr(x, 18) ^ z3.LShR(x, 3)


def _bv_small_sigma1(x: z3.BitVecRef) -> z3.BitVecRef:
    return _bv_rotr(x, 17) ^ _bv_rotr(x, 19) ^ z3.LShR(x, 10)


def _compute_gf2_inv_matrix(fn_int) -> list[int]:
    cols = [fn_int(1 << i) & MASK32 for i in range(32)]
    rows = [0] * 32
    inv_rows = [1 << j for j in range(32)]
    for j in range(32):
        r_val = 0
        for i in range(32):
            if (cols[i] >> j) & 1:
                r_val |= 1 << i
        rows[j] = r_val
    for col in range(32):
        piv = -1
        for r in range(col, 32):
            if (rows[r] >> col) & 1:
                piv = r
                break
        assert piv != -1, "Matrix not invertible over GF(2)"
        rows[col], rows[piv] = rows[piv], rows[col]
        inv_rows[col], inv_rows[piv] = inv_rows[piv], inv_rows[col]
        for r in range(32):
            if r != col and ((rows[r] >> col) & 1):
                rows[r] ^= rows[col]
                inv_rows[r] ^= inv_rows[col]
    return inv_rows


_SIGMA0_INV_ROWS = _compute_gf2_inv_matrix(fips_ref.small_sigma0)
_SIGMA1_INV_ROWS = _compute_gf2_inv_matrix(fips_ref.small_sigma1)


def _int_sigma0_inv(y: int) -> int:
    y &= MASK32
    out = 0
    for j, mask in enumerate(_SIGMA0_INV_ROWS):
        if (y & mask).bit_count() & 1:
            out |= 1 << j
    return out


def _int_sigma1_inv(y: int) -> int:
    y &= MASK32
    out = 0
    for j, mask in enumerate(_SIGMA1_INV_ROWS):
        if (y & mask).bit_count() & 1:
            out |= 1 << j
    return out


def _bv_gf2_mat_apply(inv_rows: list[int], y: z3.BitVecRef) -> z3.BitVecRef:
    cols = [0] * 32
    for j, mask in enumerate(inv_rows):
        for i in range(32):
            if (mask >> i) & 1:
                cols[i] |= 1 << j
    acc = z3.BitVecVal(0, 32)
    for i in range(32):
        if cols[i] != 0:
            acc = acc ^ z3.If(
                z3.Extract(i, i, y) == 1,
                z3.BitVecVal(cols[i], 32),
                z3.BitVecVal(0, 32),
            )
    return acc


def _bv_small_sigma0_inv(y: z3.BitVecRef) -> z3.BitVecRef:
    return _bv_gf2_mat_apply(_SIGMA0_INV_ROWS, y)


def _bv_small_sigma1_inv(y: z3.BitVecRef) -> z3.BitVecRef:
    return _bv_gf2_mat_apply(_SIGMA1_INV_ROWS, y)


def _bv_round_t1(st: tuple[z3.BitVecRef, ...], w_t: z3.BitVecRef, k_t: int) -> z3.BitVecRef:
    _, _, _, _, e, f, g, h = st
    return h + _bv_big_sigma1(e) + _bv_ch(e, f, g) + z3.BitVecVal(k_t, 32) + w_t


def _bv_round_step(
    st: tuple[z3.BitVecRef, ...], w_t: z3.BitVecRef, k_t: int
) -> tuple[z3.BitVecRef, ...]:
    a, b, c, d, e, f, g, _ = st
    t1 = _bv_round_t1(st, w_t, k_t)
    t2 = _bv_big_sigma0(a) + _bv_maj(a, b, c)
    return (t1 + t2, a, b, c, d + t1, e, f, g)


def _bv_round_inv(
    st1: tuple[z3.BitVecRef, ...], w_t: z3.BitVecRef, k_t: int
) -> tuple[z3.BitVecRef, ...]:
    a1, b1, c1, d1, e1, f1, g1, h1 = st1
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    t2 = _bv_big_sigma0(a) + _bv_maj(a, b, c)
    t1 = a1 - t2
    d = e1 - t1
    h = t1 - _bv_big_sigma1(e) - _bv_ch(e, f, g) - z3.BitVecVal(k_t, 32) - w_t
    return (a, b, c, d, e, f, g, h)


def _bv_round_step_mode(
    st_cur: tuple[z3.BitVecRef, ...],
    w_t: z3.BitVecRef,
    k_t: int,
    mode: str,
    st_pre_next: tuple[z3.BitVecRef, ...],
    t1_pre: z3.BitVecRef,
) -> tuple[z3.BitVecRef, ...]:
    a, b, c, d, e, f, g, h = st_cur
    if mode == "skip":
        return (st_pre_next[0], a, b, c, st_pre_next[4], e, f, g)
    if mode == "E_only":
        t1 = _bv_round_t1(st_cur, w_t, k_t)
        return (st_pre_next[0], a, b, c, d + t1, e, f, g)
    if mode == "A_via_T2":
        t2 = _bv_big_sigma0(a) + _bv_maj(a, b, c)
        return (t1_pre + t2, a, b, c, st_pre_next[4], e, f, g)
    if mode == "A_only":
        t1 = _bv_round_t1(st_cur, w_t, k_t)
        t2 = _bv_big_sigma0(a) + _bv_maj(a, b, c)
        return (t1 + t2, a, b, c, st_pre_next[4], e, f, g)
    if mode == "full":
        return _bv_round_step(st_cur, w_t, k_t)
    raise ValueError(f"Unsupported fwd step mode {mode!r}")


def _bv_round_inv_mode(
    st_cur: tuple[z3.BitVecRef, ...],
    w_t: z3.BitVecRef,
    k_t: int,
    mode: str,
    st_pre_prev: tuple[z3.BitVecRef, ...],
    t1_pre: z3.BitVecRef,
) -> tuple[z3.BitVecRef, ...]:
    a1, b1, c1, d1, e1, f1, g1, h1 = st_cur
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    if mode == "skip":
        return (a, b, c, st_pre_prev[3], e, f, g, st_pre_prev[7])
    if mode == "D_only":
        t2 = _bv_big_sigma0(a) + _bv_maj(a, b, c)
        t1 = a1 - t2
        d = e1 - t1
        return (a, b, c, d, e, f, g, st_pre_prev[7])
    if mode == "H_via_T1":
        h = t1_pre - _bv_big_sigma1(e) - _bv_ch(e, f, g) - z3.BitVecVal(k_t, 32) - w_t
        return (a, b, c, st_pre_prev[3], e, f, g, h)
    if mode == "full":
        return _bv_round_inv(st_cur, w_t, k_t)
    raise ValueError(f"Unsupported bwd step mode {mode!r}")


def _int_round_t1(st: tuple[int, ...], w_t: int, k_t: int) -> int:
    _, _, _, _, e, f, g, h = st
    return (h + fips_ref.big_sigma1(e) + fips_ref.ch(e, f, g) + (k_t & MASK32) + (w_t & MASK32)) & MASK32


def _int_round_step_mode(
    st_cur: tuple[int, ...],
    w_t: int,
    k_t: int,
    mode: str,
    st_pre_next: tuple[int, ...],
    t1_pre: int,
) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = st_cur
    if mode == "skip":
        return (st_pre_next[0], a, b, c, st_pre_next[4], e, f, g)
    if mode == "E_only":
        t1 = _int_round_t1(st_cur, w_t, k_t)
        return (st_pre_next[0], a, b, c, (d + t1) & MASK32, e, f, g)
    if mode == "A_via_T2":
        t2 = (fips_ref.big_sigma0(a) + fips_ref.maj(a, b, c)) & MASK32
        return ((t1_pre + t2) & MASK32, a, b, c, st_pre_next[4], e, f, g)
    if mode == "A_only":
        t1 = _int_round_t1(st_cur, w_t, k_t)
        t2 = (fips_ref.big_sigma0(a) + fips_ref.maj(a, b, c)) & MASK32
        return ((t1 + t2) & MASK32, a, b, c, st_pre_next[4], e, f, g)
    if mode == "full":
        return fips_ref.round_step(st_cur, w_t, k_t)
    raise ValueError(f"Unsupported fwd step mode {mode!r}")


def _int_round_inv_mode(
    st_cur: tuple[int, ...],
    w_t: int,
    k_t: int,
    mode: str,
    st_pre_prev: tuple[int, ...],
    t1_pre: int,
) -> tuple[int, ...]:
    a1, b1, c1, d1, e1, f1, g1, h1 = st_cur
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    if mode == "skip":
        return (a, b, c, st_pre_prev[3], e, f, g, st_pre_prev[7])
    if mode == "D_only":
        t2 = (fips_ref.big_sigma0(a) + fips_ref.maj(a, b, c)) & MASK32
        t1 = (a1 - t2) & MASK32
        d = (e1 - t1) & MASK32
        return (a, b, c, d, e, f, g, st_pre_prev[7])
    if mode == "H_via_T1":
        h = (t1_pre - fips_ref.big_sigma1(e) - fips_ref.ch(e, f, g) - (k_t & MASK32) - (w_t & MASK32)) & MASK32
        return (a, b, c, st_pre_prev[3], e, f, g, h)
    if mode == "full":
        return fips_ref.round_inv(st_cur, w_t, k_t)
    raise ValueError(f"Unsupported bwd step mode {mode!r}")


def _eval_bv_expr(
    expr: str,
    states: dict[int, tuple[z3.BitVecRef, ...]],
    ws: dict[int, z3.BitVecRef],
) -> z3.BitVecRef:
    if not _SAFE_TOKEN_RE.match(expr):
        raise ValueError(f"Unsafe characters in expression: {expr!r}")

    def _sub_ref(m: re.Match[str]) -> str:
        name, idx = m.group(1), int(m.group(2))
        if name == "W":
            if idx not in ws:
                raise KeyError(f"W[{idx}] out of scope in {expr!r}")
            return f"_W[{idx}]"
        w_idx = STATE_WORDS.index(name)
        if idx not in states:
            raise KeyError(f"{name}[{idx}] out of scope in {expr!r}")
        return f"_S[{idx}][{w_idx}]"

    py_expr = _REF_RE.sub(_sub_ref, expr)
    env: dict[str, Any] = {
        "__builtins__": {},
        "_S": states,
        "_W": ws,
        "rotr": _bv_rotr,
        "ch": _bv_ch,
        "maj": _bv_maj,
        "big_sigma0": _bv_big_sigma0,
        "big_sigma1": _bv_big_sigma1,
        "small_sigma0": _bv_small_sigma0,
        "small_sigma1": _bv_small_sigma1,
        "K": [z3.BitVecVal(k, 32) for k in fips_ref.K],
    }
    val = eval(py_expr, env, {})  # noqa: S307
    if isinstance(val, int):
        return z3.BitVecVal(val & MASK32, 32)
    return val


def _eval_int_expr(
    expr: str,
    states: dict[int, tuple[int, ...]],
    ws: dict[int, int],
) -> int:
    if not _SAFE_TOKEN_RE.match(expr):
        raise ValueError(f"Unsafe characters in expression: {expr!r}")

    def _sub_ref(m: re.Match[str]) -> str:
        name, idx = m.group(1), int(m.group(2))
        if name == "W":
            return f"_W[{idx}]"
        w_idx = STATE_WORDS.index(name)
        return f"_S[{idx}][{w_idx}]"

    py_expr = _REF_RE.sub(_sub_ref, expr)
    env: dict[str, Any] = {
        "__builtins__": {},
        "_S": states,
        "_W": ws,
        "rotr": fips_ref.rotr,
        "ch": fips_ref.ch,
        "maj": fips_ref.maj,
        "big_sigma0": fips_ref.big_sigma0,
        "big_sigma1": fips_ref.big_sigma1,
        "small_sigma0": fips_ref.small_sigma0,
        "small_sigma1": fips_ref.small_sigma1,
        "K": fips_ref.K,
    }
    return int(eval(py_expr, env, {})) & MASK32  # noqa: S307


def _check_cancellations_dag(
    cert: dict[str, Any], rounds: int, errors: list[str]
) -> list[dict[str, Any]]:
    cancellations = cert.get("message_cancellations", [])
    seen_comp: set[int] = set()
    adj: dict[int, list[int]] = {}
    valid: list[dict[str, Any]] = []

    for can in cancellations:
        t_eq = int(can["equation_round"])
        color = can["color"]
        fw = int(can["free_word"])
        cw = int(can["compensating_word"])
        direction = can.get("direction", "forward")
        if color not in ("B", "R"):
            errors.append(f"Cancellation at t={t_eq} invalid color {color!r}")
            continue
        if not (16 <= t_eq < max(rounds, 16)):
            errors.append(f"Cancellation equation_round {t_eq} out of [16, {max(rounds, 16)})")
            continue
        involved = (
            {t_eq, t_eq - 2, t_eq - 7, t_eq - 15}
            if direction == "backward"
            else {t_eq - 2, t_eq - 7, t_eq - 15, t_eq - 16}
        )
        if fw not in involved or cw not in involved or fw == cw:
            errors.append(f"Cancellation at t={t_eq} ({direction}) invalid words ({fw}, {cw})")
            continue
        if cw in seen_comp:
            errors.append(f"Word W[{cw}] used as compensating_word multiple times")
            continue
        seen_comp.add(cw)
        adj.setdefault(fw, []).append(cw)

        w_sym = {idx: z3.BitVec(f"wc_{idx}", 32) for idx in involved}
        w_sym_p = dict(w_sym)
        free_alt = z3.BitVec(f"wc_{fw}_alt", 32)
        const_c = z3.BitVec(f"cc_{t_eq}", 32)
        comp1 = z3.BitVec(f"comp1_{t_eq}", 32)
        comp2 = z3.BitVec(f"comp2_{t_eq}", 32)

        def _term(idx: int, val: z3.BitVecRef) -> z3.BitVecRef:
            if idx == t_eq - 2:
                return _bv_small_sigma1(val)
            if idx == t_eq - 15:
                return _bv_small_sigma0(val)
            return val

        s = _new_solver()
        if direction == "backward":
            def _signed(idx: int, val: z3.BitVecRef) -> z3.BitVecRef:
                tv = _term(idx, val)
                return tv if idx == t_eq else -tv

            s.add(_signed(cw, comp1) + _signed(fw, w_sym[fw]) == const_c)
            s.add(_signed(cw, comp2) + _signed(fw, free_alt) == const_c)
            w_sym[cw] = comp1
            w_sym_p[fw] = free_alt
            w_sym_p[cw] = comp2
            wt1 = (
                w_sym[t_eq]
                - _bv_small_sigma1(w_sym[t_eq - 2])
                - w_sym[t_eq - 7]
                - _bv_small_sigma0(w_sym[t_eq - 15])
            )
            wt2 = (
                w_sym_p[t_eq]
                - _bv_small_sigma1(w_sym_p[t_eq - 2])
                - w_sym_p[t_eq - 7]
                - _bv_small_sigma0(w_sym_p[t_eq - 15])
            )
        else:
            s.add(_term(cw, comp1) + _term(fw, w_sym[fw]) == const_c)
            s.add(_term(cw, comp2) + _term(fw, free_alt) == const_c)
            w_sym[cw] = comp1
            w_sym_p[fw] = free_alt
            w_sym_p[cw] = comp2
            wt1 = (
                _bv_small_sigma1(w_sym[t_eq - 2])
                + w_sym[t_eq - 7]
                + _bv_small_sigma0(w_sym[t_eq - 15])
                + w_sym[t_eq - 16]
            )
            wt2 = (
                _bv_small_sigma1(w_sym_p[t_eq - 2])
                + w_sym_p[t_eq - 7]
                + _bv_small_sigma0(w_sym_p[t_eq - 15])
                + w_sym_p[t_eq - 16]
            )
        s.add(wt1 != wt2)
        if s.check() != z3.unsat:
            errors.append(f"Cancellation t={t_eq} ({direction}) failed Z3 invariance check")
            continue
        valid.append(can)

    visiting: set[int] = set()
    visited: set[int] = set()

    def _has_cycle(n: int) -> bool:
        if n in visiting:
            return True
        if n in visited:
            return False
        visiting.add(n)
        for nxt in adj.get(n, ()):
            if _has_cycle(nxt):
                return True
        visiting.remove(n)
        visited.add(n)
        return False

    for node in list(adj):
        if _has_cycle(node):
            errors.append("Cyclic dependency in message_cancellations")
            break
    return valid


def _build_symbolic_schedule(
    rounds: int,
    basis_start: int,
    cancellations: list[dict[str, Any]],
    blue_vars: list[dict[str, Any]],
    red_vars: list[dict[str, Any]],
    pfx: str,
    gray_vals: dict[int, z3.BitVecRef] | None = None,
    can_consts: dict[int, z3.BitVecRef] | None = None,
    b_syms: dict[int, z3.BitVecRef] | None = None,
    r_syms: dict[int, z3.BitVecRef] | None = None,
) -> tuple[
    dict[int, z3.BitVecRef],
    dict[int, z3.BitVecRef],
    dict[int, z3.BitVecRef],
    dict[int, z3.BitVecRef],
    dict[int, z3.BitVecRef],
]:
    basis_end = min(rounds, basis_start + 16)
    if gray_vals is None:
        gray_vals = {t: z3.BitVec(f"{pfx}_G_{t}", 32) for t in range(basis_start, basis_end)}
    if can_consts is None:
        can_consts = {
            int(c["equation_round"]): z3.BitVec(f"{pfx}_CC_{c['equation_round']}", 32)
            for c in cancellations
        }

    b_masks: dict[int, int] = {}
    for v in blue_vars:
        if not v.get("dependent", False) and v.get("word_idx") is not None:
            idx = int(v["word_idx"])
            b_masks[idx] = b_masks.get(idx, 0) | _parse_mask(v.get("mask", "0xffffffff"))

    r_masks: dict[int, int] = {}
    for v in red_vars:
        if not v.get("dependent", False) and v.get("word_idx") is not None:
            idx = int(v["word_idx"])
            r_masks[idx] = r_masks.get(idx, 0) | _parse_mask(v.get("mask", "0xffffffff"))

    if b_syms is None:
        b_syms = {idx: z3.BitVec(f"{pfx}_B_{idx}", 32) for idx in b_masks}
    if r_syms is None:
        r_syms = {idx: z3.BitVec(f"{pfx}_R_{idx}", 32) for idx in r_masks}

    can_by_comp: dict[int, dict[str, Any]] = {
        int(c["compensating_word"]): c for c in cancellations
    }
    ws: dict[int, z3.BitVecRef] = {}

    def _resolve_basis_word(t: int) -> z3.BitVecRef:
        if t in ws:
            return ws[t]
        if t in can_by_comp:
            c = can_by_comp[t]
            t_eq = int(c["equation_round"])
            fw = int(c["free_word"])
            direction = c.get("direction", "forward")
            fw_val = _resolve_basis_word(fw)
            cc = can_consts[t_eq]

            def _apply(idx: int, v: z3.BitVecRef) -> z3.BitVecRef:
                if idx == t_eq - 2:
                    return _bv_small_sigma1(v)
                if idx == t_eq - 15:
                    return _bv_small_sigma0(v)
                return v

            if direction == "backward":
                fw_signed = _apply(fw, fw_val) if fw == t_eq else -_apply(fw, fw_val)
                comp_signed = cc - fw_signed
                if t == t_eq:
                    val = comp_signed
                elif t == t_eq - 7:
                    val = -comp_signed
                elif t == t_eq - 2:
                    val = _bv_small_sigma1_inv(-comp_signed)
                elif t == t_eq - 15:
                    val = _bv_small_sigma0_inv(-comp_signed)
                else:
                    raise ValueError(f"Backward cancellation invalid comp_w={t} at t_eq={t_eq}")
            else:
                rhs_comp = cc - _apply(fw, fw_val)
                if t in (t_eq - 7, t_eq - 16):
                    val = rhs_comp
                elif t == t_eq - 2:
                    val = _bv_small_sigma1_inv(rhs_comp)
                elif t == t_eq - 15:
                    val = _bv_small_sigma0_inv(rhs_comp)
                else:
                    raise ValueError(f"Forward cancellation invalid comp_w={t} at t_eq={t_eq}")
            ws[t] = val
            return val

        val = gray_vals[t]
        if t in b_masks:
            val = val ^ (b_syms[t] & z3.BitVecVal(b_masks[t], 32))
        if t in r_masks:
            val = val ^ (r_syms[t] & z3.BitVecVal(r_masks[t], 32))
        ws[t] = val
        return val

    for t in range(basis_start, basis_end):
        _resolve_basis_word(t)

    for t in range(basis_end, rounds):
        ws[t] = (
            _bv_small_sigma1(ws[t - 2])
            + ws[t - 7]
            + _bv_small_sigma0(ws[t - 15])
            + ws[t - 16]
        )
    for t in range(basis_start - 1, -1, -1):
        ws[t] = (
            ws[t + 16]
            - _bv_small_sigma1(ws[t + 14])
            - ws[t + 9]
            - _bv_small_sigma0(ws[t + 1])
        )

    return ws, gray_vals, can_consts, b_syms, r_syms


def _instantiate_concrete_schedule(
    rounds: int,
    basis_start: int,
    cancellations: list[dict[str, Any]],
    blue_vars: list[dict[str, Any]],
    red_vars: list[dict[str, Any]],
    gray_seed: dict[int, int],
    can_const_vals: dict[int, int],
    b_vals: dict[int, int],
    r_vals: dict[int, int],
) -> list[int]:
    basis_end = min(rounds, basis_start + 16)
    b_masks: dict[int, int] = {}
    for v in blue_vars:
        if not v.get("dependent", False) and v.get("word_idx") is not None:
            idx = int(v["word_idx"])
            b_masks[idx] = b_masks.get(idx, 0) | _parse_mask(v.get("mask", "0xffffffff"))
    r_masks: dict[int, int] = {}
    for v in red_vars:
        if not v.get("dependent", False) and v.get("word_idx") is not None:
            idx = int(v["word_idx"])
            r_masks[idx] = r_masks.get(idx, 0) | _parse_mask(v.get("mask", "0xffffffff"))

    can_by_comp = {int(c["compensating_word"]): c for c in cancellations}
    ws: dict[int, int] = {}

    def _resolve(t: int) -> int:
        if t in ws:
            return ws[t]
        if t in can_by_comp:
            c = can_by_comp[t]
            t_eq = int(c["equation_round"])
            fw = int(c["free_word"])
            direction = c.get("direction", "forward")
            fw_val = _resolve(fw)
            cc = can_const_vals[t_eq]

            def _apply(idx: int, v: int) -> int:
                if idx == t_eq - 2:
                    return fips_ref.small_sigma1(v)
                if idx == t_eq - 15:
                    return fips_ref.small_sigma0(v)
                return v

            if direction == "backward":
                fw_signed = (
                    _apply(fw, fw_val) if fw == t_eq else (-_apply(fw, fw_val)) & MASK32
                )
                comp_signed = (cc - fw_signed) & MASK32
                if t == t_eq:
                    val = comp_signed
                elif t == t_eq - 7:
                    val = (-comp_signed) & MASK32
                elif t == t_eq - 2:
                    val = _int_sigma1_inv((-comp_signed) & MASK32)
                else:
                    val = _int_sigma0_inv((-comp_signed) & MASK32)
            else:
                rhs_comp = (cc - _apply(fw, fw_val)) & MASK32
                if t in (t_eq - 7, t_eq - 16):
                    val = rhs_comp
                elif t == t_eq - 2:
                    val = _int_sigma1_inv(rhs_comp)
                else:
                    val = _int_sigma0_inv(rhs_comp)
            ws[t] = val
            return val

        val = gray_seed[t] & MASK32
        if t in b_masks:
            val ^= b_vals.get(t, 0) & b_masks[t]
        if t in r_masks:
            val ^= r_vals.get(t, 0) & r_masks[t]
        ws[t] = val & MASK32
        return ws[t]

    for t in range(basis_start, basis_end):
        _resolve(t)

    w_list = [0] * rounds
    for t in range(basis_start, basis_end):
        w_list[t] = ws[t]
    for t in range(basis_end, rounds):
        w_list[t] = (
            fips_ref.small_sigma1(w_list[t - 2])
            + w_list[t - 7]
            + fips_ref.small_sigma0(w_list[t - 15])
            + w_list[t - 16]
        ) & MASK32
    for t in range(basis_start - 1, -1, -1):
        w_list[t] = (
            w_list[t + 16]
            - fips_ref.small_sigma1(w_list[t + 14])
            - w_list[t + 9]
            - fips_ref.small_sigma0(w_list[t + 1])
        ) & MASK32

    if rounds >= 16:
        assert fips_ref.expand_schedule(w_list[:16], rounds=rounds) == w_list
    return w_list


def _verify_schedule_masks(
    cert: dict[str, Any],
    cancellations: list[dict[str, Any]],
    errors: list[str],
) -> tuple[list[int], list[int]]:
    rounds = int(cert["rounds"])
    basis_start = int(cert.get("schedule_basis_start", 0))
    if not (0 <= basis_start <= max(0, rounds - 16)):
        errors.append(f"Invalid schedule_basis_start {basis_start}")
        return [MASK32] * rounds, [MASK32] * rounds

    sched = cert.get("schedule", {})
    raw_bm = sched.get("W_blue_masks")
    raw_rm = sched.get("W_red_masks")
    if not raw_bm or not raw_rm or len(raw_bm) != rounds or len(raw_rm) != rounds:
        errors.append("Missing or wrong-length schedule.W_blue_masks / schedule.W_red_masks")
        return [MASK32] * rounds, [MASK32] * rounds

    w_b_masks = [_parse_mask(x) for x in raw_bm]
    w_r_masks = [_parse_mask(x) for x in raw_rm]

    blue_vars = cert.get("blue_vars", [])
    red_vars = cert.get("red_vars", [])

    b_ind = {
        int(v["word_idx"]): _parse_mask(v.get("mask", "0xffffffff"))
        for v in blue_vars
        if not v.get("dependent", False) and v.get("word_idx") is not None
    }
    r_ind = {
        int(v["word_idx"]): _parse_mask(v.get("mask", "0xffffffff"))
        for v in red_vars
        if not v.get("dependent", False) and v.get("word_idx") is not None
    }
    for idx, bm in b_ind.items():
        if idx in r_ind and (bm & r_ind[idx]) != 0:
            errors.append(f"Overlapping Blue/Red bit mask on independent basis word W[{idx}]")

    try:
        ws_base, g_vals, c_vals, b1, r1 = _build_symbolic_schedule(
            rounds, basis_start, cancellations, blue_vars, red_vars, "MWPSB"
        )
        b2 = {idx: z3.BitVec(f"MWPSB_B2_{idx}", 32) for idx in b1}
        r2 = {idx: z3.BitVec(f"MWPSB_R2_{idx}", 32) for idx in r1}
        ws_b2, _, _, _, _ = _build_symbolic_schedule(
            rounds, basis_start, cancellations, blue_vars, red_vars, "MWPSB2",
            gray_vals=g_vals, can_consts=c_vals, b_syms=b2, r_syms=r1
        )
        ws_r2, _, _, _, _ = _build_symbolic_schedule(
            rounds, basis_start, cancellations, blue_vars, red_vars, "MWPSR2",
            gray_vals=g_vals, can_consts=c_vals, b_syms=b1, r_syms=r2
        )
    except Exception as exc:
        errors.append(f"Schedule construction error: {exc}")
        return w_b_masks, w_r_masks

    sb = _new_solver()
    sb.add(z3.Or([
        ((ws_base[t] ^ ws_b2[t]) & z3.BitVecVal((~w_b_masks[t]) & MASK32, 32)) != 0
        for t in range(rounds)
    ]))
    if sb.check() != z3.unsat:
        for t in range(rounds):
            st = _new_solver()
            st.add(((ws_base[t] ^ ws_b2[t]) & z3.BitVecVal((~w_b_masks[t]) & MASK32, 32)) != 0)
            if st.check() != z3.unsat:
                errors.append(f"W[{t}] Blue mask {hex(w_b_masks[t])} violated in Z3!")
                break

    sr = _new_solver()
    sr.add(z3.Or([
        ((ws_base[t] ^ ws_r2[t]) & z3.BitVecVal((~w_r_masks[t]) & MASK32, 32)) != 0
        for t in range(rounds)
    ]))
    if sr.check() != z3.unsat:
        for t in range(rounds):
            st = _new_solver()
            st.add(((ws_base[t] ^ ws_r2[t]) & z3.BitVecVal((~w_r_masks[t]) & MASK32, 32)) != 0)
            if st.check() != z3.unsat:
                errors.append(f"W[{t}] Red mask {hex(w_r_masks[t])} violated in Z3!")
                break

    return w_b_masks, w_r_masks


def _expected_path_rounds(
    rounds: int,
    mode: str,
    r0: int,
    r1: int,
    match_round: int,
    match_span: int,
) -> tuple[list[int], list[int]]:
    """Return exact sequential round indices for forward (r1 -> match+span) and backward (r0 -> match)."""
    if mode == "splice_and_cut":
        fwd_target = (match_round + match_span) % rounds
        fwd_seq: list[int] = []
        cur = r1 % rounds
        if cur == fwd_target and r1 != match_round + match_span:
            # Full wrap around
            for _ in range(rounds):
                fwd_seq.append(cur)
                cur = (cur + 1) % rounds
        else:
            while cur != fwd_target:
                fwd_seq.append(cur)
                cur = (cur + 1) % rounds
                if len(fwd_seq) > rounds:
                    break

        bwd_seq: list[int] = []
        cur = r0 % rounds
        if cur == match_round and r0 != match_round:
            for _ in range(rounds):
                prv = (cur - 1) % rounds
                bwd_seq.append(prv)
                cur = prv
        else:
            while cur != match_round:
                prv = (cur - 1) % rounds
                bwd_seq.append(prv)
                cur = prv
                if len(bwd_seq) > rounds:
                    break
        return fwd_seq, bwd_seq

    # standard_iv: forward r1 -> match_round + match_span, backward R -> match_round
    fwd_seq = list(range(r1, match_round + match_span))
    bwd_seq = list(range(rounds - 1, match_round - 1, -1))
    return fwd_seq, bwd_seq


def _validate_mwp_plan(
    cert: dict[str, Any],
    rounds: int,
    mode: str,
    r0: int,
    r1: int,
    errors: list[str],
) -> tuple[list[tuple[int, str]], list[tuple[int, str]], float, float]:
    match_round = int(cert["match_round"])
    match_span = int(cert.get("match_span", 0))
    plan = cert.get("mwp_plan")
    if not plan:
        errors.append("Missing mwp_plan")
        return [], [], float(rounds), float(rounds)

    exp_fwd, exp_bwd = _expected_path_rounds(rounds, mode, r0, r1, match_round, match_span)
    raw_fwd = plan.get("fwd_rounds", [])
    raw_bwd = plan.get("bwd_rounds", [])

    if [int(x["round"]) for x in raw_fwd] != exp_fwd:
        errors.append(
            f"mwp_plan.fwd_rounds {[int(x['round']) for x in raw_fwd]} != expected {exp_fwd}"
        )
        return [], [], float(rounds), float(rounds)
    if [int(x["round"]) for x in raw_bwd] != exp_bwd:
        errors.append(
            f"mwp_plan.bwd_rounds {[int(x['round']) for x in raw_bwd]} != expected {exp_bwd}"
        )
        return [], [], float(rounds), float(rounds)

    fwd_plan: list[tuple[int, str]] = []
    r_recomp_fwd = 0.0
    for item in raw_fwd:
        m = str(item["mode"])
        if m not in FWD_STEP_COSTS:
            errors.append(f"Invalid fwd step mode {m!r} at round {item['round']}")
            return [], [], float(rounds), float(rounds)
        fwd_plan.append((int(item["round"]), m))
        r_recomp_fwd += FWD_STEP_COSTS[m]

    bwd_plan: list[tuple[int, str]] = []
    r_recomp_bwd = 0.0
    for item in raw_bwd:
        m = str(item["mode"])
        if m not in BWD_STEP_COSTS:
            errors.append(f"Invalid bwd step mode {m!r} at round {item['round']}")
            return [], [], float(rounds), float(rounds)
        bwd_plan.append((int(item["round"]), m))
        r_recomp_bwd += BWD_STEP_COSTS[m]

    return fwd_plan, bwd_plan, r_recomp_fwd, r_recomp_bwd


def _verify_mwp_biclique(
    cert: dict[str, Any],
    cancellations: list[dict[str, Any]],
    errors: list[str],
) -> tuple[int, int, int, int, float, float]:
    """Verify biclique independence and Z3-exact MwP step pruning in cone of influence.

    Returns (verified_m, k_bc, r_pre_fwd, r_pre_bwd, r_recomp_fwd, r_recomp_bwd).
    """
    rounds = int(cert["rounds"])
    mode = cert["mode"]
    if mode not in ("splice_and_cut", "standard_iv"):
        errors.append(f"Invalid mode {mode!r}")
        return 0, 0, 0, 0, float(rounds), float(rounds)

    basis_start = int(cert.get("schedule_basis_start", 0))
    bc = cert.get("biclique")
    if bc is None:
        if mode != "standard_iv":
            errors.append("splice_and_cut requires 'biclique' field")
            return 0, 0, 0, 0, float(rounds), float(rounds)
        r0, k_bc, r1 = rounds, 0, 0
    else:
        r0 = int(bc["start_round"])
        k_bc = int(bc["length"])
        r1 = r0 + k_bc
        if k_bc == 0:
            if mode != "standard_iv":
                errors.append("splice_and_cut requires biclique length > 0")
                return 0, 0, 0, 0, float(rounds), float(rounds)
            r0, r1 = rounds, 0
        elif not (0 <= r0 < r1 <= rounds):
            errors.append(f"Invalid biclique range [{r0}, {r1}) for rounds={rounds}")
            return 0, k_bc, 0, 0, float(rounds), float(rounds)
        elif mode == "standard_iv" and r0 != 0:
            errors.append(f"standard_iv biclique must start at round 0 (got {r0})")
            return 0, k_bc, 0, 0, float(rounds), float(rounds)

    match_round = int(cert["match_round"])
    match_span = int(cert.get("match_span", 0))
    if not (0 <= match_round < rounds):
        errors.append(f"Invalid match_round={match_round}")
        return 0, k_bc, 0, 0, float(rounds), float(rounds)

    fwd_plan, bwd_plan, recomp_fwd, recomp_bwd = _validate_mwp_plan(
        cert, rounds, mode, r0, r1, errors
    )
    if errors:
        return 0, k_bc, len(fwd_plan), len(bwd_plan), recomp_fwd, recomp_bwd

    blue_vars = cert.get("blue_vars", [])
    red_vars = cert.get("red_vars", [])

    g_vals = {
        t: z3.BitVec(f"MWP_G_{t}", 32)
        for t in range(basis_start, min(rounds, basis_start + 16))
    }
    c_vals = {
        int(c["equation_round"]): z3.BitVec(f"MWP_CC_{c['equation_round']}", 32)
        for c in cancellations
    }

    b_zero = {
        int(v["word_idx"]): z3.BitVecVal(0, 32)
        for v in blue_vars
        if not v.get("dependent", False) and v.get("word_idx") is not None
    }
    r_zero = {
        int(v["word_idx"]): z3.BitVecVal(0, 32)
        for v in red_vars
        if not v.get("dependent", False) and v.get("word_idx") is not None
    }
    b_i = {idx: z3.BitVec(f"MWP_Bi_{idx}", 32) for idx in b_zero}
    r_j = {idx: z3.BitVec(f"MWP_Rj_{idx}", 32) for idx in r_zero}

    ws_00, _, _, _, _ = _build_symbolic_schedule(
        rounds, basis_start, cancellations, blue_vars, red_vars, "MWP00", g_vals, c_vals, b_zero, r_zero
    )
    ws_i0, _, _, _, _ = _build_symbolic_schedule(
        rounds, basis_start, cancellations, blue_vars, red_vars, "MWPi0", g_vals, c_vals, b_i, r_zero
    )
    ws_0j, _, _, _, _ = _build_symbolic_schedule(
        rounds, basis_start, cancellations, blue_vars, red_vars, "MWP0j", g_vals, c_vals, b_zero, r_j
    )
    ws_ij, _, _, _, _ = _build_symbolic_schedule(
        rounds, basis_start, cancellations, blue_vars, red_vars, "MWPij", g_vals, c_vals, b_i, r_j
    )

    h0_bv = tuple(z3.BitVecVal(w, 32) for w in fips_ref.H0)
    target = tuple(z3.BitVec(f"MWP_TGT_{w}", 32) for w in STATE_WORDS)

    if mode == "standard_iv":
        s_r0_0 = h0_bv
        if k_bc > 0:
            s_r1_0 = s_r0_0
            s_r1_i = s_r0_0
            for t in range(r0, r1):
                s_r1_0 = _bv_round_step(s_r1_0, ws_00[t], fips_ref.K[t])
                s_r1_i = _bv_round_step(s_r1_i, ws_i0[t], fips_ref.K[t])
            s_r0_j = s_r1_0
            for t in range(r1 - 1, r0 - 1, -1):
                s_r0_j = _bv_round_inv(s_r0_j, ws_0j[t], fips_ref.K[t])
            # In standard_iv, S[0][j] MUST equal H0 and F(H0, ws_ij) == s_r1_i
            s_r1_ij = s_r0_j
            for t in range(r0, r1):
                s_r1_ij = _bv_round_step(s_r1_ij, ws_ij[t], fips_ref.K[t])
            sbc = _new_solver()
            sbc.add(z3.Or(
                [s_r0_j[k] != h0_bv[k] for k in range(8)]
                + [s_r1_ij[k] != s_r1_i[k] for k in range(8)]
            ))
            if sbc.check() != z3.unsat:
                errors.append("standard_iv biclique [0..k_bc-1] failed Z3 H0/independence proof!")
        else:
            s_r1_i = h0_bv
            s_r0_j = tuple(target[k] - h0_bv[k] for k in range(8))
    else:
        s_r0_0 = tuple(z3.BitVec(f"S_r0_0_{w}", 32) for w in STATE_WORDS)
        s_r1_0 = s_r0_0
        s_r1_i = s_r0_0
        for t in range(r0, r1):
            s_r1_0 = _bv_round_step(s_r1_0, ws_00[t], fips_ref.K[t])
            s_r1_i = _bv_round_step(s_r1_i, ws_i0[t], fips_ref.K[t])
        s_r0_j = s_r1_0
        for t in range(r1 - 1, r0 - 1, -1):
            s_r0_j = _bv_round_inv(s_r0_j, ws_0j[t], fips_ref.K[t])
        s_r1_ij = s_r0_j
        for t in range(r0, r1):
            s_r1_ij = _bv_round_step(s_r1_ij, ws_ij[t], fips_ref.K[t])
        sbc = _new_solver()
        sbc.add(z3.Or([s_r1_ij[k] != s_r1_i[k] for k in range(8)]))
        if sbc.check() != z3.unsat:
            errors.append(
                f"Biclique [{r0}..{r1-1}] FAILED Z3 differential independence proof F(S[r0][j], W[i,j]) == S[r1][i]!"
            )

    # 1. Precomputed Forward trajectory S_fwd_pre[t] using (i, 0)
    fwd_init_st = (
        tuple(target[k] - s_r1_i[k] for k in range(8))
        if (r1 == rounds and mode == "splice_and_cut")
        else s_r1_i
    )
    fwd_pre_states: dict[int, tuple[z3.BitVecRef, ...]] = {r1 % rounds: fwd_init_st}
    if r1 == rounds and mode == "splice_and_cut":
        fwd_pre_states[rounds] = s_r1_i
    fwd_pre_t1: dict[int, z3.BitVecRef] = {}
    cur = r1 % rounds
    for t_rnd, _ in fwd_plan:
        assert cur == t_rnd
        fwd_pre_t1[t_rnd] = _bv_round_t1(fwd_pre_states[cur], ws_i0[t_rnd], fips_ref.K[t_rnd])
        nxt_st = _bv_round_step(fwd_pre_states[cur], ws_i0[t_rnd], fips_ref.K[t_rnd])
        nxt = t_rnd + 1
        fwd_pre_states[nxt] = nxt_st
        if nxt == rounds and mode == "splice_and_cut":
            fwd_pre_states[0] = tuple(target[k] - nxt_st[k] for k in range(8))
            cur = 0
        else:
            cur = nxt

    # 2. Actual (unskipped) and Plan (MwP-skipped) Forward trajectories using (i, j)
    fwd_act_states: dict[int, tuple[z3.BitVecRef, ...]] = {r1 % rounds: fwd_init_st}
    fwd_plan_states: dict[int, tuple[z3.BitVecRef, ...]] = {r1 % rounds: fwd_init_st}
    if r1 == rounds and mode == "splice_and_cut":
        fwd_act_states[rounds] = s_r1_i
        fwd_plan_states[rounds] = s_r1_i
    cur = r1 % rounds
    for t_rnd, step_mode in fwd_plan:
        nxt = t_rnd + 1
        act_nxt = _bv_round_step(fwd_act_states[cur], ws_ij[t_rnd], fips_ref.K[t_rnd])
        plan_nxt = _bv_round_step_mode(
            fwd_plan_states[cur],
            ws_ij[t_rnd],
            fips_ref.K[t_rnd],
            step_mode,
            fwd_pre_states[nxt],
            fwd_pre_t1[t_rnd],
        )
        fwd_act_states[nxt] = act_nxt
        fwd_plan_states[nxt] = plan_nxt
        if nxt == rounds and mode == "splice_and_cut":
            wrap_act = tuple(target[k] - act_nxt[k] for k in range(8))
            wrap_pln = tuple(target[k] - plan_nxt[k] for k in range(8))
            fwd_act_states[0] = wrap_act
            fwd_plan_states[0] = wrap_pln
            cur = 0
        else:
            cur = nxt

    # 3. Precomputed Backward trajectory S_bwd_pre[t] using (0, j)
    bwd_start_key = rounds if mode == "standard_iv" else (r0 % rounds)
    bwd_init_st = tuple(target[k] - h0_bv[k] for k in range(8)) if mode == "standard_iv" else s_r0_j
    bwd_pre_states: dict[int, tuple[z3.BitVecRef, ...]] = {bwd_start_key: bwd_init_st}
    bwd_pre_t1: dict[int, z3.BitVecRef] = {}
    cur = bwd_start_key
    for t_rnd, _ in bwd_plan:
        if cur == 0 and mode == "splice_and_cut":
            bwd_pre_states[rounds] = tuple(target[k] - bwd_pre_states[0][k] for k in range(8))
            cur = rounds
        assert cur - 1 == t_rnd
        st_c = bwd_pre_states[cur]
        t2_c = _bv_big_sigma0(st_c[1]) + _bv_maj(st_c[1], st_c[2], st_c[3])
        bwd_pre_t1[t_rnd] = st_c[0] - t2_c
        bwd_pre_states[t_rnd] = _bv_round_inv(st_c, ws_0j[t_rnd], fips_ref.K[t_rnd])
        cur = t_rnd

    # 4. Actual and Plan Backward trajectories using (i, j)
    bwd_act_states: dict[int, tuple[z3.BitVecRef, ...]] = {bwd_start_key: bwd_init_st}
    bwd_plan_states: dict[int, tuple[z3.BitVecRef, ...]] = {bwd_start_key: bwd_init_st}
    cur = bwd_start_key
    for t_rnd, step_mode in bwd_plan:
        if cur == 0 and mode == "splice_and_cut":
            bwd_act_states[rounds] = tuple(target[k] - bwd_act_states[0][k] for k in range(8))
            bwd_plan_states[rounds] = tuple(target[k] - bwd_plan_states[0][k] for k in range(8))
            cur = rounds
        act_prv = _bv_round_inv(bwd_act_states[cur], ws_ij[t_rnd], fips_ref.K[t_rnd])
        plan_prv = _bv_round_inv_mode(
            bwd_plan_states[cur],
            ws_ij[t_rnd],
            fips_ref.K[t_rnd],
            step_mode,
            bwd_pre_states[t_rnd],
            bwd_pre_t1[t_rnd],
        )
        bwd_act_states[t_rnd] = act_prv
        bwd_plan_states[t_rnd] = plan_prv
        cur = t_rnd

    # 5. Shared identity check trajectory [match_round .. match_round + match_span]
    sym_states: dict[int, tuple[z3.BitVecRef, ...]] = {
        match_round: tuple(z3.BitVec(f"MWP_M_{w}_{match_round}", 32) for w in STATE_WORDS)
    }
    sym_states_2: dict[int, tuple[z3.BitVecRef, ...]] = {
        match_round: tuple(z3.BitVec(f"MWP_M2_{w}_{match_round}", 32) for w in STATE_WORDS)
    }
    ws_m2, _, _, _, _ = _build_symbolic_schedule(
        rounds, basis_start, cancellations, blue_vars, red_vars, "MWPM2"
    )
    for step in range(match_span):
        c_rnd = match_round + step
        sym_states[c_rnd + 1] = _bv_round_step(
            sym_states[c_rnd], ws_ij[c_rnd % rounds], fips_ref.K[c_rnd % rounds]
        )
        sym_states_2[c_rnd + 1] = _bv_round_step(
            sym_states_2[c_rnd], ws_m2[c_rnd % rounds], fips_ref.K[c_rnd % rounds]
        )

    eqs = cert.get("matching", {}).get("equations", [])
    if not eqs:
        errors.append("No matching equations specified")
        return 0, k_bc, len(fwd_plan), len(bwd_plan), recomp_fwd, recomp_bwd

    verified_m = 0
    prior_pairs: list[tuple[z3.BitVecRef, z3.BitVecRef]] = []
    for eq in eqs:
        eq_id = eq.get("id", "?")
        bits = int(eq["bits"])
        lhs_expr = eq["lhs_fwd"]
        rhs_expr = eq["rhs_bwd"]
        mask_val = _parse_mask(eq.get("mask", "0xffffffff"))
        if not (1 <= bits <= 32) or bin(mask_val).count("1") != bits:
            errors.append(f"Equation {eq_id}: bits={bits} != popcount(mask={hex(mask_val)})")
            continue
        m_bv = z3.BitVecVal(mask_val, 32)

        try:
            # Z3 UNSAT proof 1: Forward MwP plan == Exact unskipped forward inside cone of LHS & mask
            lhs_act = _eval_bv_expr(lhs_expr, fwd_act_states, ws_ij) & m_bv
            lhs_pln = _eval_bv_expr(lhs_expr, fwd_plan_states, ws_ij) & m_bv
            sf = _new_solver()
            sf.add(lhs_act != lhs_pln)
            if sf.check() != z3.unsat:
                errors.append(
                    f"Equation {eq_id} Forward MwP skipped steps FAULTY (depend on Red in cone of {lhs_expr} & {hex(mask_val)})!"
                )
                continue

            # Z3 UNSAT proof 2: Backward MwP plan == Exact unskipped backward inside cone of RHS & mask
            rhs_act = _eval_bv_expr(rhs_expr, bwd_act_states, ws_ij) & m_bv
            rhs_pln = _eval_bv_expr(rhs_expr, bwd_plan_states, ws_ij) & m_bv
            sb = _new_solver()
            sb.add(rhs_act != rhs_pln)
            if sb.check() != z3.unsat:
                errors.append(
                    f"Equation {eq_id} Backward MwP skipped steps FAULTY (depend on Blue in cone of {rhs_expr} & {hex(mask_val)})!"
                )
                continue

            # Z3 UNSAT proof 3: Algebraic identity LHS & mask == RHS & mask
            lhs_m = _eval_bv_expr(lhs_expr, sym_states, ws_ij) & m_bv
            rhs_m = _eval_bv_expr(rhs_expr, sym_states, ws_ij) & m_bv
            sid = _new_solver()
            sid.add(lhs_m != rhs_m)
            if sid.check() != z3.unsat:
                errors.append(f"Equation {eq_id} FAILED Z3 identity proof!")
                continue

            # Per-bit variability across all masked positions:
            # Every bit b in mask_val must be able to toggle independently while all
            # prior equations AND all other masked bits of this equation remain equal.
            lhs_m2 = _eval_bv_expr(lhs_expr, sym_states_2, ws_m2) & m_bv
            set_bits = [b for b in range(32) if (mask_val >> b) & 1]
            sind = _new_solver()
            for p1, p2 in prior_pairs:
                sind.add(p1 == p2)
            ind_ok = True
            for b in set_bits:
                other_mask = mask_val ^ (1 << b)
                sind.push()
                if other_mask:
                    om_bv = z3.BitVecVal(other_mask, 32)
                    sind.add((lhs_m & om_bv) == (lhs_m2 & om_bv))
                sind.add(z3.Extract(b, b, lhs_m) != z3.Extract(b, b, lhs_m2))
                chk = sind.check()
                sind.pop()
                if chk != z3.sat:
                    errors.append(
                        f"Equation {eq_id} bit {b} not independent of prior equations / other masked bits (Z3={chk})"
                    )
                    ind_ok = False
                    break
            if not ind_ok:
                continue
            prior_pairs.append((lhs_m, lhs_m2))
            verified_m += bits
        except Exception as exc:
            errors.append(f"Equation {eq_id} verification error: {exc}")

    return verified_m, k_bc, len(fwd_plan), len(bwd_plan), recomp_fwd, recomp_bwd


def _empirical_fips_test(
    cert: dict[str, Any],
    cancellations: list[dict[str, Any]],
    errors: list[str],
    rng_seed: int = 20261130,
) -> None:
    """Empirical instantiation test using fips_ref.py on concrete (Gray, B, R) tuples."""
    rounds = int(cert["rounds"])
    mode = cert["mode"]
    basis_start = int(cert.get("schedule_basis_start", 0))
    basis_end = min(rounds, basis_start + 16)
    blue_vars = cert.get("blue_vars", [])
    red_vars = cert.get("red_vars", [])
    match_round = int(cert["match_round"])
    match_span = int(cert.get("match_span", 0))
    eqs = cert.get("matching", {}).get("equations", [])
    bc = cert.get("biclique")
    r0 = rounds if bc is None else int(bc["start_round"])
    k_bc = 0 if bc is None else int(bc["length"])
    if k_bc == 0:
        r0, r1 = rounds, 0
    else:
        r1 = r0 + k_bc

    fwd_plan, bwd_plan, _, _ = _validate_mwp_plan(cert, rounds, mode, r0, r1, errors)
    if errors:
        return

    rng = random.Random(rng_seed)
    for trial in range(3):
        gray_seed = {t: rng.getrandbits(32) for t in range(basis_start, basis_end)}
        can_consts = {int(c["equation_round"]): rng.getrandbits(32) for c in cancellations}
        b_list = [
            {
                int(v["word_idx"]): rng.getrandbits(32)
                for v in blue_vars
                if not v.get("dependent", False) and v.get("word_idx") is not None
            }
            for _ in range(3)
        ]
        r_list = [
            {
                int(v["word_idx"]): rng.getrandbits(32)
                for v in red_vars
                if not v.get("dependent", False) and v.get("word_idx") is not None
            }
            for _ in range(3)
        ]
        target = tuple(rng.getrandbits(32) for _ in range(8))
        s_r0_0 = fips_ref.H0 if mode == "standard_iv" else tuple(rng.getrandbits(32) for _ in range(8))

        if k_bc > 0:
            w_00 = _instantiate_concrete_schedule(
                rounds, basis_start, cancellations, blue_vars, red_vars, gray_seed, can_consts, {}, {}
            )
            s_r1_0 = s_r0_0
            for t in range(r0, r1):
                s_r1_0 = fips_ref.round_step(s_r1_0, w_00[t], fips_ref.K[t])
        else:
            s_r1_0 = s_r0_0

        # Precompute S_fwd_pre[i] and S_bwd_pre[j]
        s_r1_i: list[tuple[int, ...]] = []
        fwd_pre_i: list[tuple[dict[int, tuple[int, ...]], dict[int, int]]] = []
        for bi in b_list:
            wi0 = _instantiate_concrete_schedule(
                rounds, basis_start, cancellations, blue_vars, red_vars, gray_seed, can_consts, bi, {}
            )
            st = s_r0_0
            for t in range(r0, r1):
                st = fips_ref.round_step(st, wi0[t], fips_ref.K[t])
            s_r1_i.append(st)

            fwd_init_st = (
                tuple((target[k] - st[k]) & MASK32 for k in range(8))
                if (r1 == rounds and mode == "splice_and_cut")
                else st
            )
            f_pre: dict[int, tuple[int, ...]] = {r1 % rounds: fwd_init_st}
            if r1 == rounds and mode == "splice_and_cut":
                f_pre[rounds] = st
            t1_pre: dict[int, int] = {}
            cur = r1 % rounds
            for t_rnd, _ in fwd_plan:
                t1_pre[t_rnd] = _int_round_t1(f_pre[cur], wi0[t_rnd], fips_ref.K[t_rnd])
                nxt_st = fips_ref.round_step(f_pre[cur], wi0[t_rnd], fips_ref.K[t_rnd])
                nxt = t_rnd + 1
                f_pre[nxt] = nxt_st
                if nxt == rounds and mode == "splice_and_cut":
                    f_pre[0] = tuple((target[k] - nxt_st[k]) & MASK32 for k in range(8))
                    cur = 0
                else:
                    cur = nxt
            fwd_pre_i.append((f_pre, t1_pre))

        s_r0_j: list[tuple[int, ...]] = []
        bwd_pre_j: list[tuple[dict[int, tuple[int, ...]], dict[int, int]]] = []
        for rj in r_list:
            w0j = _instantiate_concrete_schedule(
                rounds, basis_start, cancellations, blue_vars, red_vars, gray_seed, can_consts, {}, rj
            )
            if k_bc > 0:
                st = s_r1_0
                for t in range(r1 - 1, r0 - 1, -1):
                    st = fips_ref.round_inv(st, w0j[t], fips_ref.K[t])
                if mode == "standard_iv" and st != fips_ref.H0:
                    errors.append(f"Empirical standard_iv S[0][j] != H0 at trial={trial}")
                    return
            else:
                st = tuple((target[k] - fips_ref.H0[k]) & MASK32 for k in range(8))
            s_r0_j.append(st)

            bwd_start_key = rounds if mode == "standard_iv" else (r0 % rounds)
            bwd_init_c = tuple((target[k] - fips_ref.H0[k]) & MASK32 for k in range(8)) if mode == "standard_iv" else st
            b_pre: dict[int, tuple[int, ...]] = {bwd_start_key: bwd_init_c}
            t1_bpre: dict[int, int] = {}
            cur = bwd_start_key
            for t_rnd, _ in bwd_plan:
                if cur == 0 and mode == "splice_and_cut":
                    b_pre[rounds] = tuple((target[k] - b_pre[0][k]) & MASK32 for k in range(8))
                    cur = rounds
                st_c = b_pre[cur]
                t2_c = (fips_ref.big_sigma0(st_c[1]) + fips_ref.maj(st_c[1], st_c[2], st_c[3])) & MASK32
                t1_bpre[t_rnd] = (st_c[0] - t2_c) & MASK32
                b_pre[t_rnd] = fips_ref.round_inv(st_c, w0j[t_rnd], fips_ref.K[t_rnd])
                cur = t_rnd
            bwd_pre_j.append((b_pre, t1_bpre))

        for ii, bi in enumerate(b_list):
            for jj, rj in enumerate(r_list):
                wij = _instantiate_concrete_schedule(
                    rounds, basis_start, cancellations, blue_vars, red_vars, gray_seed, can_consts, bi, rj
                )
                if k_bc > 0:
                    st_chk = s_r0_j[jj]
                    for t in range(r0, r1):
                        st_chk = fips_ref.round_step(st_chk, wij[t], fips_ref.K[t])
                    if st_chk != s_r1_i[ii]:
                        errors.append(
                            f"Empirical fips_ref biclique mismatch at trial={trial}, i={ii}, j={jj}"
                        )
                        return

                f_pre, f_t1_pre = fwd_pre_i[ii]
                fwd_init_ij = (
                    tuple((target[k] - s_r1_i[ii][k]) & MASK32 for k in range(8))
                    if (r1 == rounds and mode == "splice_and_cut")
                    else s_r1_i[ii]
                )
                f_act: dict[int, tuple[int, ...]] = {r1 % rounds: fwd_init_ij}
                f_pln: dict[int, tuple[int, ...]] = {r1 % rounds: fwd_init_ij}
                if r1 == rounds and mode == "splice_and_cut":
                    f_act[rounds] = s_r1_i[ii]
                    f_pln[rounds] = s_r1_i[ii]
                cur = r1 % rounds
                for t_rnd, step_mode in fwd_plan:
                    nxt = t_rnd + 1
                    act_nxt = fips_ref.round_step(f_act[cur], wij[t_rnd], fips_ref.K[t_rnd])
                    pln_nxt = _int_round_step_mode(
                        f_pln[cur], wij[t_rnd], fips_ref.K[t_rnd], step_mode, f_pre[nxt], f_t1_pre[t_rnd]
                    )
                    f_act[nxt] = act_nxt
                    f_pln[nxt] = pln_nxt
                    if nxt == rounds and mode == "splice_and_cut":
                        f_act[0] = tuple((target[k] - act_nxt[k]) & MASK32 for k in range(8))
                        f_pln[0] = tuple((target[k] - pln_nxt[k]) & MASK32 for k in range(8))
                        cur = 0
                    else:
                        cur = nxt

                b_pre, b_t1_pre = bwd_pre_j[jj]
                bwd_start_key = rounds if mode == "standard_iv" else (r0 % rounds)
                bwd_init_ij = tuple((target[k] - fips_ref.H0[k]) & MASK32 for k in range(8)) if mode == "standard_iv" else s_r0_j[jj]
                b_act: dict[int, tuple[int, ...]] = {bwd_start_key: bwd_init_ij}
                b_pln: dict[int, tuple[int, ...]] = {bwd_start_key: bwd_init_ij}
                cur = bwd_start_key
                for t_rnd, step_mode in bwd_plan:
                    if cur == 0 and mode == "splice_and_cut":
                        b_act[rounds] = tuple((target[k] - b_act[0][k]) & MASK32 for k in range(8))
                        b_pln[rounds] = tuple((target[k] - b_pln[0][k]) & MASK32 for k in range(8))
                        cur = rounds
                    act_prv = fips_ref.round_inv(b_act[cur], wij[t_rnd], fips_ref.K[t_rnd])
                    pln_prv = _int_round_inv_mode(
                        b_pln[cur], wij[t_rnd], fips_ref.K[t_rnd], step_mode, b_pre[t_rnd], b_t1_pre[t_rnd]
                    )
                    b_act[t_rnd] = act_prv
                    b_pln[t_rnd] = pln_prv
                    cur = t_rnd

                w_map = {t: wij[t] for t in range(rounds)}
                for eq in eqs:
                    m_val = _parse_mask(eq["mask"])
                    if (_eval_int_expr(eq["lhs_fwd"], f_pln, w_map) & m_val) != (
                        _eval_int_expr(eq["lhs_fwd"], f_act, w_map) & m_val
                    ):
                        errors.append(
                            f"Empirical fips_ref Forward MwP mismatch at trial={trial}, i={ii}, j={jj}"
                        )
                        return
                    if (_eval_int_expr(eq["rhs_bwd"], b_pln, w_map) & m_val) != (
                        _eval_int_expr(eq["rhs_bwd"], b_act, w_map) & m_val
                    ):
                        errors.append(
                            f"Empirical fips_ref Backward MwP mismatch at trial={trial}, i={ii}, j={jj}"
                        )
                        return


def _verify_complexity_accounting(
    cert: dict[str, Any],
    verified_m: int,
    k_bc: int,
    actual_r_pre_fwd: int,
    actual_r_pre_bwd: int,
    actual_r_recomp_fwd: float,
    actual_r_recomp_bwd: float,
    errors: list[str],
) -> dict[str, Any]:
    rounds = int(cert["rounds"])
    blue_vars = cert.get("blue_vars", [])
    red_vars = cert.get("red_vars", [])
    acc = cert.get("accounting", {})

    comp_words = {int(c["compensating_word"]) for c in cert.get("message_cancellations", [])}
    calc_db = 0
    for v in blue_vars:
        if v.get("dependent", False):
            continue
        if v.get("word_idx") is not None and int(v["word_idx"]) in comp_words:
            errors.append(f"Compensating word W[{v['word_idx']}] cannot count as independent Blue DOF")
        mask = _parse_mask(v.get("mask", "0xffffffff"))
        bits = int(v.get("bit_count", bin(mask).count("1")))
        if bits != bin(mask).count("1"):
            errors.append(f"Blue var {v.get('name')} bit_count={bits} != popcount(mask={hex(mask)})")
        calc_db += bits

    calc_dr = 0
    for v in red_vars:
        if v.get("dependent", False):
            continue
        if v.get("word_idx") is not None and int(v["word_idx"]) in comp_words:
            errors.append(f"Compensating word W[{v['word_idx']}] cannot count as independent Red DOF")
        mask = _parse_mask(v.get("mask", "0xffffffff"))
        bits = int(v.get("bit_count", bin(mask).count("1")))
        if bits != bin(mask).count("1"):
            errors.append(f"Red var {v.get('name')} bit_count={bits} != popcount(mask={hex(mask)})")
        calc_dr += bits

    c_cond = int(acc.get("conditioning_bits_c", 0))
    if c_cond < 0:
        errors.append(f"Invalid negative conditioning_bits_c={c_cond}")
        c_cond = 0

    if calc_db <= 0 or calc_dr <= 0 or verified_m <= 0:
        errors.append(f"Positive d_B={calc_db}, d_R={calc_dr}, m={verified_m} required")
        return {}

    if int(acc.get("d_B", -1)) != calc_db:
        errors.append(f"d_B mismatch: cert={acc.get('d_B')} vs verified={calc_db}")
    if int(acc.get("d_R", -1)) != calc_dr:
        errors.append(f"d_R mismatch: cert={acc.get('d_R')} vs verified={calc_dr}")
    if int(acc.get("m", -1)) != verified_m:
        errors.append(f"m mismatch: cert={acc.get('m')} vs verified={verified_m}")

    r_pre_fwd = int(acc.get("R_pre_fwd", -1))
    r_pre_bwd = int(acc.get("R_pre_bwd", -1))
    r_recomp_fwd = float(acc.get("R_recomp_fwd", -1.0))
    r_recomp_bwd = float(acc.get("R_recomp_bwd", -1.0))
    min_fp = (rounds - k_bc) if verified_m < 256 else 0
    r_fp = float(acc.get("R_fp", -1.0))

    if r_pre_fwd < actual_r_pre_fwd:
        errors.append(f"Uncounted R_pre_fwd={r_pre_fwd} < actual={actual_r_pre_fwd}")
    if r_pre_bwd < actual_r_pre_bwd:
        errors.append(f"Uncounted R_pre_bwd={r_pre_bwd} < actual={actual_r_pre_bwd}")
    if r_recomp_fwd + 1e-9 < actual_r_recomp_fwd:
        errors.append(f"Uncounted R_recomp_fwd={r_recomp_fwd} < actual={actual_r_recomp_fwd}")
    if r_recomp_bwd + 1e-9 < actual_r_recomp_bwd:
        errors.append(f"Uncounted R_recomp_bwd={r_recomp_bwd} < actual={actual_r_recomp_bwd}")
    if r_fp + 1e-9 < min_fp:
        errors.append(f"Uncounted false-positive check R_fp={r_fp} < minimum={min_fp}")

    expected_c_bc = ((2 ** calc_db) + (2 ** calc_dr)) * (k_bc / rounds) if k_bc > 0 else 0.0
    cert_c_bc = float(acc.get("C_bc", expected_c_bc))
    if k_bc > 0 and cert_c_bc + 1e-9 < expected_c_bc:
        errors.append(f"Undercounted C_bc={cert_c_bc} < expected={expected_c_bc:.4f}")

    c_inner = (
        cert_c_bc
        + (2 ** calc_db) * (r_pre_fwd / rounds)
        + (2 ** calc_dr) * (r_pre_bwd / rounds)
        + (2 ** (calc_db + calc_dr)) * ((r_recomp_fwd + r_recomp_bwd) / rounds)
        + (2.0 ** (calc_db + calc_dr - verified_m)) * (r_fp / rounds)
    )
    exact_log2 = 256.0 - calc_db - calc_dr + c_cond + math.log2(c_inner)
    if exact_log2 >= 256.0 - 1e-6:
        errors.append(f"Complexity NOT strictly below 2^256: log2(C_total)={exact_log2:.6f} >= 256")

    cert_log2 = acc.get("complexity_log2")
    if cert_log2 is not None and abs(float(cert_log2) - exact_log2) > 1e-3:
        errors.append(f"complexity_log2 mismatch: cert={cert_log2} vs exact={exact_log2:.6f}")

    return {
        "rounds": rounds,
        "attack_family": cert.get("attack_family"),
        "mode": cert.get("mode"),
        "d_B": calc_db,
        "d_R": calc_dr,
        "m": verified_m,
        "c_cond": c_cond,
        "k_bc": k_bc,
        "R_pre_fwd": r_pre_fwd,
        "R_pre_bwd": r_pre_bwd,
        "R_recomp_fwd": r_recomp_fwd,
        "R_recomp_bwd": r_recomp_bwd,
        "R_fp": r_fp,
        "complexity_log2": round(exact_log2, 4),
    }


def verify_certificate(cert: dict[str, Any]) -> tuple[bool, list[str], dict[str, Any]]:
    errors: list[str] = []
    for req in (
        "rounds",
        "attack_family",
        "mode",
        "match_round",
        "schedule",
        "blue_vars",
        "red_vars",
        "mwp_plan",
        "matching",
        "accounting",
    ):
        if req not in cert:
            errors.append(f"Missing required field: {req}")
    if errors:
        return False, errors, {}

    rounds = int(cert["rounds"])
    if not (1 <= rounds <= 64):
        errors.append(f"Invalid rounds={rounds}")
        return False, errors, {}

    family = cert["attack_family"]
    if family not in ("mwp_biclique", "mwp_mitm"):
        errors.append(f"Invalid attack_family={family!r}")
        return False, errors, {}

    cancellations = _check_cancellations_dag(cert, rounds, errors)
    _verify_schedule_masks(cert, cancellations, errors)
    verified_m, k_bc, r_pre_fwd, r_pre_bwd, r_rec_fwd, r_rec_bwd = _verify_mwp_biclique(
        cert, cancellations, errors
    )

    if not errors:
        _empirical_fips_test(cert, cancellations, errors)

    summary = _verify_complexity_accounting(
        cert, verified_m, k_bc, r_pre_fwd, r_pre_bwd, r_rec_fwd, r_rec_bwd, errors
    )
    return len(errors) == 0, errors, summary


def _make_selftest_r42_cert() -> dict[str, Any]:
    """Build a valid R=42 splice_and_cut 8-round MwP Biclique certificate for self-test."""
    rounds = 42
    basis_start = 6
    # Red owns W[6..14] (W[14] free, top 4 bits = 0xf0000000), 8 fwd cancellations -> W[15..29] Red-free
    # Blue owns W[15,17,19,21] (W[15] free, top 4 bits = 0xf0000000), 3 bwd cancellations -> W[0..14] Blue-free
    w_b = ["0x0"] * rounds
    for t in [15, 17, 19, 21] + list(range(22, rounds)):
        w_b[t] = "0xffffffff"
    w_b[15] = "0xf0000000"

    w_r = ["0x0"] * rounds
    for t in range(15):
        w_r[t] = "0xffffffff"
    w_r[14] = "0xf0000000"
    for t in range(30, rounds):
        w_r[t] = "0xffffffff"

    # Biclique [11..18] (L=8): [11..14] Blue-free, [15..18] Red-free
    # Match on E[35] (m=32 bits):
    # Forward 19..34: 19..29 skip (Red-free!), 30 full, 31..34 E_only (T2/A[32..35] never feed E[35]!) -> 3.0 rounds!
    # Backward 11..0 -> 42..35: 10..0 skip (Blue-free!), 41..38 full, 37..35 skip (E[35] = H[38]!) -> 4.0 rounds!
    fwd_rounds = [{"round": t, "mode": "skip"} for t in range(19, 30)]
    fwd_rounds.append({"round": 30, "mode": "full"})
    for t in range(31, 35):
        fwd_rounds.append({"round": t, "mode": "E_only"})

    bwd_rounds = [{"round": t, "mode": "skip"} for t in range(10, -1, -1)]
    for t in range(41, 37, -1):
        bwd_rounds.append({"round": t, "mode": "full"})
    for t in range(37, 34, -1):
        bwd_rounds.append({"round": t, "mode": "skip"})

    d_b, d_r, m_bits, k_bc = 4, 4, 32, 8
    r_pre_fwd, r_pre_bwd = len(fwd_rounds), len(bwd_rounds)
    r_rec_fwd = sum(FWD_STEP_COSTS[x["mode"]] for x in fwd_rounds)
    r_rec_bwd = sum(BWD_STEP_COSTS[x["mode"]] for x in bwd_rounds)
    r_fp = rounds - k_bc
    c_bc = ((2 ** d_b) + (2 ** d_r)) * (k_bc / rounds)

    return {
        "rounds": rounds,
        "attack_family": "mwp_biclique",
        "mode": "splice_and_cut",
        "schedule_basis_start": basis_start,
        "match_round": 35,
        "match_span": 0,
        "biclique": {"start_round": 11, "length": k_bc},
        "schedule": {"W_blue_masks": w_b, "W_red_masks": w_r},
        "blue_vars": [
            {"name": "W[15]", "word_idx": 15, "mask": "0xf0000000", "bit_count": 4, "dependent": False},
            {"name": "W[17]", "word_idx": 17, "mask": "0xffffffff", "bit_count": 32, "dependent": True},
            {"name": "W[19]", "word_idx": 19, "mask": "0xffffffff", "bit_count": 32, "dependent": True},
            {"name": "W[21]", "word_idx": 21, "mask": "0xffffffff", "bit_count": 32, "dependent": True},
        ],
        "red_vars": [
            {"name": "W[14]", "word_idx": 14, "mask": "0xf0000000", "bit_count": 4, "dependent": False},
            *[
                {"name": f"W[{i}]", "word_idx": i, "mask": "0xffffffff", "bit_count": 32, "dependent": True}
                for i in range(6, 14)
            ],
        ],
        "message_cancellations": [
            {"equation_round": 21, "direction": "backward", "color": "B", "free_word": 19, "compensating_word": 21},
            {"equation_round": 19, "direction": "backward", "color": "B", "free_word": 17, "compensating_word": 19},
            {"equation_round": 17, "direction": "backward", "color": "B", "free_word": 15, "compensating_word": 17},
            *[
                {"equation_round": 29 - k, "direction": "forward", "color": "R", "free_word": 14 - k, "compensating_word": 13 - k}
                for k in range(8)
            ],
        ],
        "mwp_plan": {
            "fwd_rounds": fwd_rounds,
            "bwd_rounds": bwd_rounds,
        },
        "matching": {
            "equations": [
                {
                    "id": "mwp_E35_full",
                    "type": "direct",
                    "bits": m_bits,
                    "mask": "0xffffffff",
                    "lhs_fwd": "E[35]",
                    "rhs_bwd": "E[35]",
                }
            ]
        },
        "accounting": {
            "d_B": d_b,
            "d_R": d_r,
            "m": m_bits,
            "conditioning_bits_c": 0,
            "R_pre_fwd": r_pre_fwd,
            "R_pre_bwd": r_pre_bwd,
            "R_recomp_fwd": r_rec_fwd,
            "R_recomp_bwd": r_rec_bwd,
            "R_fp": r_fp,
            "C_bc": c_bc,
        },
    }


def run_self_test() -> None:
    """Run 1 positive + 4 adversarial negative self-tests."""
    good_cert = _make_selftest_r42_cert()
    ok, errs, summ = verify_certificate(good_cert)
    assert ok, f"Positive R=42 MwP self-test failed: {errs}"
    assert summ["complexity_log2"] < 256.0, f"Expected <256, got {summ}"

    # Adversarial 1: Fake forward skip (round 30 actually introduces Red W[30] into E[35] cone!)
    bad_fwd_skip = json.loads(json.dumps(good_cert))
    for item in bad_fwd_skip["mwp_plan"]["fwd_rounds"]:
        if item["round"] == 30:
            item["mode"] = "skip"
    bad_fwd_skip["accounting"]["R_recomp_fwd"] -= 1.0
    ok1, errs1, _ = verify_certificate(bad_fwd_skip)
    assert not ok1, "Adversarial fake forward skip unexpectedly PASSED!"

    # Adversarial 2: Fake backward skip / half-skip (round 38 needs H[38]=E[35]; D_only skips H[38]!)
    bad_bwd_skip = json.loads(json.dumps(good_cert))
    for item in bad_bwd_skip["mwp_plan"]["bwd_rounds"]:
        if item["round"] == 38:
            item["mode"] = "D_only"
    bad_bwd_skip["accounting"]["R_recomp_bwd"] -= 0.5
    ok2, errs2, _ = verify_certificate(bad_bwd_skip)
    assert not ok2, "Adversarial fake backward D_only skip unexpectedly PASSED!"

    # Adversarial 3: Leaked biclique trail (extend biclique to [11..20] while making W[19] Blue/Red colliding or W[14] & W[15] overlap)
    bad_bc = json.loads(json.dumps(good_cert))
    bad_bc["blue_vars"].append(
        {"name": "W[12]", "word_idx": 12, "mask": "0x0000000f", "bit_count": 4, "dependent": False}
    )
    bad_bc["accounting"]["d_B"] = 8
    bad_bc["schedule"]["W_blue_masks"] = ["0xffffffff"] * 42
    ok3, errs3, _ = verify_certificate(bad_bc)
    assert not ok3, "Adversarial leaked biclique trail unexpectedly PASSED!"

    # Adversarial 4: Complexity >= 2^256 (hidden conditioning or full-round recomputation)
    bad_cost = json.loads(json.dumps(good_cert))
    bad_cost["accounting"]["conditioning_bits_c"] = 3
    ok4, errs4, _ = verify_certificate(bad_cost)
    assert not ok4, "Adversarial C_total >= 2^256 unexpectedly PASSED!"

    # Adversarial 5: Degenerate middle bit (bit 7 forced to 0 while claiming full 32-bit mask)
    bad_bit7 = json.loads(json.dumps(good_cert))
    bad_bit7["matching"]["equations"][0]["lhs_fwd"] = "(E[35] & 0xffffff7f)"
    bad_bit7["matching"]["equations"][0]["rhs_bwd"] = "(E[35] & 0xffffff7f)"
    ok5, errs5, _ = verify_certificate(bad_bit7)
    assert not ok5, "Adversarial degenerate bit-7 equation unexpectedly PASSED!"

    print(
        f"PASS: mwp_biclique_verify.py self-tests (1 positive R=42 @ 2^{summ['complexity_log2']} + 5 adversarial rejections, all 32 bit positions checked) succeeded."
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify SHA-256 MwP Biclique v3 certificates")
    parser.add_argument("--self-test", action="store_true", help="Run built-in self-tests")
    parser.add_argument("--all", action="store_true", help="Require and verify the complete published certificate set")
    parser.add_argument("files", nargs="*", help="Certificate JSON paths or globs")
    args = parser.parse_args(argv)

    paths: list[str] = []
    release_dir = SCRIPT_DIR.parent / "mitm_certs_v3"
    if args.all:
        found = {p.name for p in release_dir.glob("*.json") if p.is_file()}
        missing = sorted(RELEASE_CERTIFICATES.keys() - found)
        unexpected = sorted(found - RELEASE_CERTIFICATES.keys())
        if missing or unexpected:
            if missing:
                print("Missing release certificates: " + ", ".join(missing), file=sys.stderr)
            if unexpected:
                print("Unexpected release certificates: " + ", ".join(unexpected), file=sys.stderr)
            return 1
        paths.extend(str(release_dir / name) for name in sorted(RELEASE_CERTIFICATES))

    if args.self_test:
        run_self_test()
        if not args.all and not args.files:
            return 0

    for pat in args.files:
        matched = sorted(glob.glob(pat))
        paths.extend(matched if matched else [pat])

    if not paths:
        parser.print_help()
        return 1

    all_ok = True
    for p in paths:
        with open(p, "r", encoding="utf-8") as fh:
            cert = json.load(fh)
        path = Path(p)
        if args.all and path.parent == release_dir and path.name in RELEASE_CERTIFICATES:
            mode, rounds = RELEASE_CERTIFICATES[path.name]
            if not isinstance(cert, dict) or (cert.get("mode"), cert.get("rounds")) != (mode, rounds):
                print(f"[FAIL] {path.name}: expected mode={mode}, rounds={rounds}", file=sys.stderr)
                all_ok = False
                continue
        ok, errs, summ = verify_certificate(cert)
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] {Path(p).name}: {summ}")
        if not ok:
            all_ok = False
            for e in errs:
                print(f"   ERROR: {e}")

    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
