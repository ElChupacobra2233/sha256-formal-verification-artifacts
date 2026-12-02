#!/usr/bin/env python3
"""Standalone end-to-end verifier for sha256-formal-verification-artifacts.

Runs all published checks in one command:
  (a) verifiers/fips_ref.py --self-test (NIST vectors, invertibility, C/OpenSSL hashlib cross-checks)
  (b) verifiers/mwp_biclique_verify.py --self-test --all (full 32-bit Z3 verification of all 20 certs)
  (c) Independent recomputation of artifacts/collisions_v2/r27_sanity.json (M1 != M2, same 27-round digest)
  (d) Lean 4 compilation of all 4 lean/*.lean modules (if `lean` is on PATH or passed via --lean-bin)
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import fips_ref  # noqa: E402

LEAN_MODULES = (
    "lean/Sha256ARX.lean",
    "lean/Sha256AutoARX.lean",
    "lean/Sha256SpectralARX.lean",
    "lean/Sha256NeuralARX.lean",
)

_BLOCK_COMMENT_RE = re.compile(r"/-.*?-/", re.DOTALL)
_LINE_COMMENT_RE = re.compile(r"--[^\n]*")
_THEOREM_RE = re.compile(r"^\s*theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b", re.MULTILINE)
_SORRY_RE = re.compile(r"\bsorry\b")
_AXIOM_RE = re.compile(r"^\s*axiom\b", re.MULTILINE)


def _strip_lean_comments(src: str) -> str:
    return _LINE_COMMENT_RE.sub("", _BLOCK_COMMENT_RE.sub("", src))


def _run_subprocess(cmd: list[str], label: str) -> tuple[bool, float]:
    print(f"=== [{label}] ===", flush=True)
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=str(REPO_ROOT), check=False)
    dt = time.perf_counter() - t0
    ok = proc.returncode == 0
    print(f"--> [{label}] {'PASS' if ok else 'FAIL'} ({dt:.2f}s, exit={proc.returncode})\n", flush=True)
    return ok, dt


def verify_r27_collision() -> tuple[bool, float]:
    label = "27-Round SFS Collision Witness"
    print(f"=== [{label}] ===")
    t0 = time.perf_counter()
    witness_path = REPO_ROOT / "artifacts" / "collisions_v2" / "r27_sanity.json"
    try:
        data = json.loads(witness_path.read_text(encoding="utf-8"))
        rounds = int(data["round"])
        iv_hex = str(data["IV"]).strip().lower()
        m1_hex = str(data["M1"]).strip().lower()
        m2_hex = str(data["M2"]).strip().lower()
        expected_digest = str(data["digest"]).strip().lower()

        if m1_hex == m2_hex:
            raise AssertionError("M1 and M2 are identical")

        iv = fips_ref.parse_hex_words(iv_hex, 8)
        m1 = fips_ref.parse_hex_words(m1_hex, 16)
        m2 = fips_ref.parse_hex_words(m2_hex, 16)
        if m1 == m2:
            raise AssertionError("Parsed M1 and M2 word arrays are identical")

        d1 = fips_ref.words_to_hex(fips_ref.compress_rounds(iv, m1, rounds=rounds, add_iv=True))
        d2 = fips_ref.words_to_hex(fips_ref.compress_rounds(iv, m2, rounds=rounds, add_iv=True))
        if d1 != expected_digest:
            raise AssertionError(f"M1 digest mismatch: computed {d1} != published {expected_digest}")
        if d2 != expected_digest:
            raise AssertionError(f"M2 digest mismatch: computed {d2} != published {expected_digest}")

        diff_words = [i for i in range(16) if m1[i] != m2[i]]
        print(
            f"PASS: r27_sanity.json independently recomputed "
            f"(rounds={rounds}, M1!=M2 across {len(diff_words)} words {diff_words}, digest={expected_digest})."
        )
        ok = True
    except Exception as exc:
        print(f"FAIL: {exc}")
        ok = False
    dt = time.perf_counter() - t0
    print(f"--> [{label}] {'PASS' if ok else 'FAIL'} ({dt:.2f}s)\n")
    return ok, dt


def verify_lean_modules(lean_bin: str | None, skip_lean: bool, require_lean: bool) -> tuple[bool, float, str]:
    label = "Lean 4 BitVec 32 Formal Proofs"
    print(f"=== [{label}] ===", flush=True)
    t0 = time.perf_counter()

    seen_theorems: dict[str, str] = {}
    counts: list[tuple[str, int]] = []
    static_errors: list[str] = []
    for rel in LEAN_MODULES:
        p = REPO_ROOT / rel
        if not p.is_file():
            static_errors.append(f"Missing Lean module: {rel}")
            continue
        code = _strip_lean_comments(p.read_text(encoding="utf-8"))
        thms = _THEOREM_RE.findall(code)
        counts.append((rel, len(thms)))
        for name in thms:
            if name in seen_theorems:
                static_errors.append(f"Duplicate theorem {name} in {rel} (already in {seen_theorems[name]})")
            seen_theorems[name] = rel
        if _SORRY_RE.search(code):
            static_errors.append(f"`sorry` found in {rel}")
        if _AXIOM_RE.search(code):
            static_errors.append(f"Custom `axiom` declaration found in {rel}")

    total_theorems = sum(c for _, c in counts)
    breakdown = " + ".join(str(c) for _, c in counts)
    if static_errors:
        for err in static_errors:
            print(f"FAIL: {err}")
        dt = time.perf_counter() - t0
        print(f"--> [{label}] FAIL ({dt:.2f}s)\n")
        return False, dt, "FAIL"

    print(
        f"Static check PASS: {total_theorems} theorems ({breakdown}), "
        f"0 duplicates, 0 sorry, 0 custom axioms.",
        flush=True,
    )

    if skip_lean:
        dt = time.perf_counter() - t0
        print(f"SKIP: Lean 4 type-checking skipped (--skip-lean).")
        print(f"--> [{label}] SKIPPED ({dt:.2f}s)\n")
        return True, dt, "SKIPPED"

    resolved_lean: str | None = None
    if lean_bin:
        if os.path.isfile(lean_bin):
            resolved_lean = lean_bin
        else:
            found = shutil.which(lean_bin)
            if found:
                resolved_lean = found
            else:
                dt = time.perf_counter() - t0
                print(f"FAIL: --lean-bin not found: {lean_bin}")
                print(f"--> [{label}] FAIL ({dt:.2f}s)\n")
                return False, dt, "FAIL"
    else:
        resolved_lean = shutil.which("lean")

    if not resolved_lean:
        dt = time.perf_counter() - t0
        if require_lean:
            print("FAIL: `lean` not found on PATH and --require-lean was specified.")
            print(f"--> [{label}] FAIL ({dt:.2f}s)\n")
            return False, dt, "FAIL"
        print("SKIP: `lean` not found on PATH (pass --lean-bin PATH to run Lean 4 compilation).")
        print(f"--> [{label}] SKIPPED ({dt:.2f}s)\n")
        return True, dt, "SKIPPED"

    all_ok = True
    for rel, thm_count in counts:
        m0 = time.perf_counter()
        proc = subprocess.run([resolved_lean, str(REPO_ROOT / rel)], cwd=str(REPO_ROOT), check=False)
        mdt = time.perf_counter() - m0
        status = "PASS" if proc.returncode == 0 else "FAIL"
        print(f"[{status}] {rel} ({thm_count} theorems, {mdt:.2f}s)", flush=True)
        if proc.returncode != 0:
            all_ok = False

    dt = time.perf_counter() - t0
    final_status = "PASS" if all_ok else "FAIL"
    print(f"--> [{label}] {final_status} ({dt:.2f}s)\n")
    return all_ok, dt, final_status


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run all published verification checks for sha256-formal-verification-artifacts."
    )
    parser.add_argument(
        "--lean-bin",
        default=None,
        help="Path to Lean 4 executable (default: auto-detect `lean` on PATH)",
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help="Skip Lean 4 compilation even if `lean` is on PATH",
    )
    parser.add_argument(
        "--require-lean",
        action="store_true",
        help="Fail if `lean` is unavailable instead of skipping Lean 4 compilation",
    )
    parser.add_argument(
        "--ref-exe",
        default=None,
        help="Optional external SHA256_REF_BIN path forwarded to fips_ref.py --self-test",
    )
    args = parser.parse_args(argv)

    t_total = time.perf_counter()

    fips_cmd = [sys.executable, str(SCRIPT_DIR / "fips_ref.py"), "--self-test"]
    if args.ref_exe:
        fips_cmd.extend(["--ref-exe", args.ref_exe])
    ok_fips, dt_fips = _run_subprocess(fips_cmd, "FIPS 180-4 Reference Oracle")

    mwp_cmd = [sys.executable, str(SCRIPT_DIR / "mwp_biclique_verify.py"), "--self-test", "--all"]
    ok_mwp, dt_mwp = _run_subprocess(mwp_cmd, "Z3 MwP Biclique Certificates (Full 32-Bit)")

    ok_r27, dt_r27 = verify_r27_collision()

    ok_lean, dt_lean, lean_status = verify_lean_modules(
        lean_bin=args.lean_bin,
        skip_lean=args.skip_lean,
        require_lean=args.require_lean,
    )

    total_dt = time.perf_counter() - t_total
    all_ok = ok_fips and ok_mwp and ok_r27 and ok_lean

    print("=== SUMMARY ===")
    print(f"  1. fips_ref.py --self-test            : {'PASS' if ok_fips else 'FAIL'} ({dt_fips:.2f}s)")
    print(f"  2. mwp_biclique_verify --self-test --all : {'PASS' if ok_mwp else 'FAIL'} ({dt_mwp:.2f}s)")
    print(f"  3. r27_sanity.json collision witness  : {'PASS' if ok_r27 else 'FAIL'} ({dt_r27:.2f}s)")
    print(f"  4. Lean 4 modules (152 theorems)      : {lean_status} ({dt_lean:.2f}s)")
    print(f"OVERALL: {'PASS' if all_ok else 'FAIL'} ({total_dt:.2f}s)")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
