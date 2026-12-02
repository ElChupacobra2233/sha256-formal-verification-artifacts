#!/usr/bin/env python3
"""Immutable FIPS 180-4 SHA-256 reference and round-step verifier."""

from __future__ import annotations

import argparse
import hashlib
import math
import os
import random
import subprocess
import sys
from typing import Sequence

MASK32 = 0xFFFFFFFF
DEFAULT_REF_EXE = os.environ.get("SHA256_REF_BIN", "")


def _first_primes(count: int) -> list[int]:
    primes: list[int] = []
    cand = 2
    while len(primes) < count:
        is_p = True
        for p in primes:
            if p * p > cand:
                break
            if cand % p == 0:
                is_p = False
                break
        if is_p:
            primes.append(cand)
        cand += 1
    return primes


def _icbrt(n: int) -> int:
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


_PRIMES_64 = _first_primes(64)
H0: tuple[int, ...] = tuple(math.isqrt(p << 64) & MASK32 for p in _PRIMES_64[:8])
K: tuple[int, ...] = tuple(_icbrt(p << 96) & MASK32 for p in _PRIMES_64)


def rotr(x: int, n: int) -> int:
    x &= MASK32
    return ((x >> n) | (x << (32 - n))) & MASK32


def ch(e: int, f: int, g: int) -> int:
    return ((e & f) ^ ((~e) & g)) & MASK32


def maj(a: int, b: int, c: int) -> int:
    return ((a & b) ^ (a & c) ^ (b & c)) & MASK32


def big_sigma0(x: int) -> int:
    return rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22)


def big_sigma1(x: int) -> int:
    return rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25)


def small_sigma0(x: int) -> int:
    return rotr(x, 7) ^ rotr(x, 18) ^ ((x & MASK32) >> 3)


def small_sigma1(x: int) -> int:
    return rotr(x, 17) ^ rotr(x, 19) ^ ((x & MASK32) >> 10)


def expand_schedule(
    block: Sequence[int] | None = None,
    rounds: int = 64,
    raw_w: Sequence[int] | None = None,
) -> list[int]:
    """Expand a 16-word block into rounds W[0..rounds-1], or validate raw_w."""
    if not (1 <= rounds <= 64):
        raise ValueError(f"rounds must be in 1..64, got {rounds}")
    if raw_w is not None:
        if len(raw_w) < rounds:
            raise ValueError(f"raw_w length {len(raw_w)} < rounds {rounds}")
        return [w & MASK32 for w in raw_w[:rounds]]
    if block is None or len(block) != 16:
        raise ValueError("block must have exactly 16 uint32 words")
    w = [x & MASK32 for x in block]
    if rounds <= 16:
        return w[:rounds]
    for t in range(16, rounds):
        val = (small_sigma1(w[t - 2]) + w[t - 7] + small_sigma0(w[t - 15]) + w[t - 16]) & MASK32
        w.append(val)
    return w


def round_step(state: Sequence[int], w_t: int, k_t: int) -> tuple[int, ...]:
    """Single FIPS 180-4 round transition: state_t -> state_{t+1}."""
    a, b, c, d, e, f, g, h = (x & MASK32 for x in state)
    t1 = (h + big_sigma1(e) + ch(e, f, g) + (k_t & MASK32) + (w_t & MASK32)) & MASK32
    t2 = (big_sigma0(a) + maj(a, b, c)) & MASK32
    return (
        (t1 + t2) & MASK32,
        a,
        b,
        c,
        (d + t1) & MASK32,
        e,
        f,
        g,
    )


def round_inv(next_state: Sequence[int], w_t: int, k_t: int) -> tuple[int, ...]:
    """Exact single-round backward inversion: state_{t+1} + W[t] -> state_t."""
    a1, b1, c1, d1, e1, f1, g1, h1 = (x & MASK32 for x in next_state)
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    t2 = (big_sigma0(a) + maj(a, b, c)) & MASK32
    t1 = (a1 - t2) & MASK32
    d = (e1 - t1) & MASK32
    h = (t1 - big_sigma1(e) - ch(e, f, g) - (k_t & MASK32) - (w_t & MASK32)) & MASK32
    return (a, b, c, d, e, f, g, h)


def compress_rounds(
    iv: Sequence[int],
    block: Sequence[int] | None = None,
    rounds: int = 64,
    add_iv: bool = True,
    raw_w: Sequence[int] | None = None,
    start_round: int = 0,
) -> tuple[int, ...]:
    """Run SHA-256 compression from start_round for `rounds` steps (or up to `rounds` when start_round=0)."""
    if len(iv) != 8:
        raise ValueError("iv must have 8 uint32 words")
    total_end = start_round + rounds
    if not (0 <= start_round < total_end <= 64):
        raise ValueError(f"invalid round range [{start_round}, {total_end})")
    w = expand_schedule(block=block, rounds=total_end, raw_w=raw_w)
    state = tuple(x & MASK32 for x in iv)
    for t in range(start_round, total_end):
        state = round_step(state, w[t], K[t])
    if add_iv:
        return tuple((iv[i] + state[i]) & MASK32 for i in range(8))
    return state


def invert_rounds(
    end_state: Sequence[int],
    w_schedule: Sequence[int],
    end_round: int,
    start_round: int = 0,
) -> tuple[int, ...]:
    """Invert compression state from round `end_round` back to `start_round`."""
    if len(end_state) != 8:
        raise ValueError("end_state must have 8 uint32 words")
    if not (0 <= start_round <= end_round <= 64):
        raise ValueError(f"invalid round range [{start_round}, {end_round}]")
    if len(w_schedule) < end_round:
        raise ValueError("w_schedule shorter than end_round")
    state = tuple(x & MASK32 for x in end_state)
    for t in range(end_round - 1, start_round - 1, -1):
        state = round_inv(state, w_schedule[t], K[t])
    return state


def pad_message(msg: bytes) -> bytes:
    bit_len = len(msg) * 8
    pad_len = (55 - len(msg)) % 64
    return msg + b"\x80" + (b"\x00" * pad_len) + bit_len.to_bytes(8, "big")


def bytes_to_blocks(data: bytes) -> list[list[int]]:
    if len(data) % 64 != 0:
        raise ValueError("data length must be a multiple of 64 bytes")
    blocks: list[list[int]] = []
    for off in range(0, len(data), 64):
        blk = [int.from_bytes(data[off + 4 * i : off + 4 * (i + 1)], "big") for i in range(16)]
        blocks.append(blk)
    return blocks


def sha256_bytes(msg: bytes, rounds: int = 64) -> bytes:
    cv = H0
    for blk in bytes_to_blocks(pad_message(msg)):
        cv = compress_rounds(cv, blk, rounds=rounds, add_iv=True)
    return b"".join(w.to_bytes(4, "big") for w in cv)


def parse_hex_words(hex_str: str, expected_words: int) -> list[int]:
    s = hex_str.strip().lower()
    if len(s) != expected_words * 8:
        raise ValueError(f"expected {expected_words * 8} hex chars, got {len(s)}")
    return [int(s[8 * i : 8 * (i + 1)], 16) for i in range(expected_words)]


def words_to_hex(words: Sequence[int]) -> str:
    return "".join(f"{w & MASK32:08x}" for w in words)


def leading_zero_bits(digest_words: Sequence[int]) -> int:
    total = 0
    for w in digest_words:
        w &= MASK32
        if w == 0:
            total += 32
        else:
            total += 32 - w.bit_length()
            break
    return total


def run_self_test(ref_exe: str | None = DEFAULT_REF_EXE) -> dict[str, object]:
    # 1. Constants check against NIST FIPS 180-4 spot checks and prime generation
    assert H0[0] == 0x6A09E667 and H0[7] == 0x5BE0CD19, "H0 mismatch"
    assert K[0] == 0x428A2F98 and K[63] == 0xC67178F2, "K mismatch"

    # 2. NIST FIPS 180-4 test vectors (empty, "abc", 56-byte two-block)
    vectors = [
        (b"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        (b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
    ]
    for msg, expected in vectors:
        got = sha256_bytes(msg, rounds=64).hex()
        assert got == expected, f"NIST mismatch for {msg!r}: {got} != {expected}"
        assert got == hashlib.sha256(msg).hexdigest(), "hashlib mismatch"

    # 3. Single-round and multi-round forward/backward invertibility
    rng = random.Random(20261129)
    for _ in range(32):
        iv = [rng.getrandbits(32) for _ in range(8)]
        blk = [rng.getrandbits(32) for _ in range(16)]
        w = expand_schedule(blk, rounds=64)
        st = tuple(iv)
        states = [st]
        for t in range(64):
            st = round_step(st, w[t], K[t])
            states.append(st)
            assert round_inv(st, w[t], K[t]) == states[-2], f"round_inv failed at t={t}"
        for r in (1, 8, 16, 28, 48, 64):
            recovered = invert_rounds(states[r], w, end_round=r, start_round=0)
            assert recovered == tuple(iv), f"invert_rounds failed at r={r}"
            digest = compress_rounds(iv, blk, rounds=r, add_iv=True)
            expected_digest = tuple((iv[i] + states[r][i]) & MASK32 for i in range(8))
            assert digest == expected_digest

    # 4. Mandatory independent cross-check against Python's compiled C/OpenSSL hashlib.sha256
    boundary_lengths = (0, 1, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 255, 256)
    hashlib_checked = 0
    for msg_len in boundary_lengths:
        msg = rng.randbytes(msg_len)
        py_dig = sha256_bytes(msg, rounds=64)
        c_dig = hashlib.sha256(msg).digest()
        assert py_dig == c_dig, f"hashlib boundary cross-check failed at len={msg_len}"
        hashlib_checked += 1
    for _ in range(64):
        msg_len = rng.randint(0, 512)
        msg = rng.randbytes(msg_len)
        py_dig = sha256_bytes(msg, rounds=64)
        c_dig = hashlib.sha256(msg).digest()
        assert py_dig == c_dig, f"hashlib random cross-check failed at len={msg_len}"
        hashlib_checked += 1

    # 5. Optional cross-check against external SHA256_REF_BIN if explicitly configured
    external_ref_ran = False
    if ref_exe:
        if not os.path.isfile(ref_exe):
            raise FileNotFoundError(f"Configured SHA256_REF_BIN does not exist: {ref_exe}")
        res = subprocess.run([ref_exe, "--self-test"], capture_output=True, text=True, check=False)
        assert res.returncode == 0, f"sha256_ref --self-test failed: {res.stderr}"
        iv_hex = words_to_hex(H0)
        for r in (1, 4, 16, 28, 64):
            b1 = [rng.getrandbits(32) for _ in range(16)]
            b2 = [rng.getrandbits(32) for _ in range(16)]
            tr = subprocess.run(
                [ref_exe, "--trace", str(r), iv_hex, words_to_hex(b1), words_to_hex(b2)],
                capture_output=True,
                text=True,
                check=False,
            )
            assert tr.returncode == 0, f"sha256_ref --trace failed at r={r}"
            last_line = [ln for ln in tr.stdout.strip().splitlines() if ln.startswith("DIGEST_MATCH=")][-1]
            ref_digest = last_line.split("DIGEST=")[1].strip()
            py_digest = words_to_hex(compress_rounds(H0, b1, rounds=r, add_iv=True))
            assert py_digest == ref_digest, f"r={r} digest mismatch: {py_digest} != {ref_digest}"
        external_ref_ran = True

    return {
        "nist_vectors": len(vectors),
        "invertibility_trials": 32,
        "hashlib_crosschecks": hashlib_checked,
        "external_ref_ran": external_ref_ran,
        "external_ref_path": ref_exe if external_ref_ran else None,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="FIPS 180-4 SHA-256 reference and round-step verifier")
    parser.add_argument("--self-test", action="store_true", help="Run full self-tests and cross-check")
    parser.add_argument("--ref-exe", default=DEFAULT_REF_EXE, help="Optional path to external SHA256_REF_BIN")
    parser.add_argument("--no-ref-exe", action="store_true", help="Skip optional external SHA256_REF_BIN cross-check")
    parser.add_argument("--compress", nargs=3, metavar=("ROUNDS", "IV_HEX", "BLOCK_HEX"))
    parser.add_argument(
        "--verify-preimage",
        nargs=4,
        metavar=("ROUNDS", "IV_HEX", "BLOCK_HEX", "TARGET_HEX"),
    )
    parser.add_argument("--zero-bits", type=int, default=None, help="Verify >= Z leading zero bits")
    args = parser.parse_args(argv)

    if args.self_test:
        ref = None if args.no_ref_exe else (args.ref_exe or None)
        summary = run_self_test(ref)
        if summary["external_ref_ran"]:
            ext_status = f"RAN ({summary['external_ref_path']})"
        elif args.no_ref_exe:
            ext_status = "SKIPPED (--no-ref-exe)"
        else:
            ext_status = "SKIPPED (SHA256_REF_BIN not set)"
        print(
            f"PASS: fips_ref.py self-tests succeeded "
            f"(NIST {summary['nist_vectors']}/{summary['nist_vectors']}, "
            f"invertibility {summary['invertibility_trials']}/{summary['invertibility_trials']}, "
            f"hashlib.sha256 C/OpenSSL cross-checks {summary['hashlib_crosschecks']}/{summary['hashlib_crosschecks']}; "
            f"optional external SHA256_REF_BIN: {ext_status})."
        )
        return 0

    if args.compress:
        r_str, iv_hex, blk_hex = args.compress
        r = int(r_str)
        iv = parse_hex_words(iv_hex, 8)
        blk = parse_hex_words(blk_hex, 16)
        digest = compress_rounds(iv, blk, rounds=r, add_iv=True)
        print(words_to_hex(digest))
        return 0

    if args.verify_preimage:
        r_str, iv_hex, blk_hex, tgt_hex = args.verify_preimage
        r = int(r_str)
        iv = parse_hex_words(iv_hex, 8)
        blk = parse_hex_words(blk_hex, 16)
        digest = compress_rounds(iv, blk, rounds=r, add_iv=True)
        digest_hex = words_to_hex(digest)
        if args.zero_bits is not None:
            lzb = leading_zero_bits(digest)
            ok = lzb >= args.zero_bits
            print(f"{'PASS' if ok else 'FAIL'} rounds={r} lzb={lzb} required={args.zero_bits} digest={digest_hex}")
            return 0 if ok else 1
        tgt = parse_hex_words(tgt_hex, 8)
        ok = list(digest) == tgt
        print(f"{'PASS' if ok else 'FAIL'} rounds={r} digest={digest_hex}")
        return 0 if ok else 1

    parser.print_help()
    return 1


if __name__ == "__main__":
    sys.exit(main())
