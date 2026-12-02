# SHA-256 Mathematical Frontier — Phase 3 Grand Independent Audit Report

**Repository Scope:** Public Verification Bundle (`sha256-formal-verification-artifacts`, sanitized excerpt of the Phase 3 audit report)  
**Unified Standalone Verifier:** [verifiers/verify_all.py](../verifiers/verify_all.py)\
**Locked Reference Oracle:** [verifiers/fips_ref.py](../verifiers/fips_ref.py)  
**Independent MwP Verifier:** [verifiers/mwp_biclique_verify.py](../verifiers/mwp_biclique_verify.py)

---

## 1. Executive Summary & Unified Audit Sign-Off

Phase 3 extended the SHA-256 verification suite across four coordinated research tracks while keeping all Phase 1/2 locked Lean 4 proofs (`lean/Sha256ARX.lean`, `lean/Sha256AutoARX.lean`) and core FIPS 180-4 compression logic untouched.

All published artifacts in this repository can be independently verified end-to-end with a single command (`python verifiers/verify_all.py`, optionally passing `--lean-bin PATH` if `lean` is not on `PATH`), which exits with code `0`:

| Track / Component | Public Reproducible Check (`verifiers/verify_all.py`) | Observed Result |
|---|---|---|
| FIPS 180-4 Reference Oracle | `fips_ref.py --self-test` (NIST 3/3 + 32 invertibility trials + 79 C/OpenSSL `hashlib.sha256` cross-checks; optional external `SHA256_REF_BIN` explicitly reported) | **PASS** — NIST 3/3, invertibility 32/32, `hashlib.sha256` C/OpenSSL cross-check 79/79 PASS |
| MwP Bicliques | `mwp_biclique_verify.py --self-test --all`: `Z3 BitVec(32)` cone and identity checks and per-bit variability across all 32 positions + `fips_ref.py` empirical trials + `C_total` accounting on `mitm_certs_v3/*.json` | **PASS** — `1` pos + `5` adv self-test PASS; **20 / 20** certs verified across **all 32 bit positions** (`sc` `R=42..64` @ `2^252.8341..2^254.7690`; `std_iv` `R=42..52` @ `2^254.9414..2^255.2162`) |
| Neural Distinguisher & Laws | `lean` compilation + static checks (`0` sorry, `0` custom axioms, `0` duplicates) on `lean/Sha256NeuralARX.lean` *(private neural training/eval scripts omitted)* | **PASS** — **17 / 17** Lean 4 theorems verified; private fresh-seed evals reached `r=8` (`z=18.0` @ `100k`) & `r=9` (`z=11.1..12.96` @ `400k`) |
| Hybrid & 2-Adic Spectra | `lean` compilation + static checks (`0` sorry, `0` custom axioms, `0` duplicates) on `lean/Sha256SpectralARX.lean` *(private spectral scripts omitted)* | **PASS** — **26 / 26** Lean 4 theorems verified; private fresh `N=131,072` evals (`r=7` hybrid `0.5070`, `r=5` `R+` `0.4420`, `r=10` local collision `z=-9.5`, `r=12` FF `1.0`) |
| Multi-Window SFS Collision | Independent recomputation of `artifacts/collisions_v2/r27_sanity.json` (`M1 != M2`, matching 27-round digest from `IV`) via `fips_ref.py` | **PASS** — `r27_sanity.json` independently recomputed and verified (`r* = 27` in our SAT runs) |

---

## 2. Cumulative Lean 4 Formalization Summary (`152` Theorems Total)

All four `.lean` modules compile cleanly under `lean` with **zero `sorry`**, **zero `sorryAx`**, **zero explicit custom `axiom` declarations** (only standard `propext`, `Classical.choice`, `Quot.sound`, and `bv_decide` native reflection certificates), and **zero duplicate public theorem names** across the entire suite:

| Phase | Lean 4 File | Public `BitVec 32` Theorems | Scope |
|---:|---|---:|---|
| 1 | [lean/Sha256ARX.lean](../lean/Sha256ARX.lean) | `50` | Core FIPS 180-4 ARX primitives, round bijections, carry/XOR bounds |
| 2 | [lean/Sha256AutoARX.lean](../lean/Sha256AutoARX.lean) | `59` | Partial-target backward couplings, CSA trees, 1..5R carry-firewalls & zero-leak differentials |
| 3 | [lean/Sha256SpectralARX.lean](../lean/Sha256SpectralARX.lean) | `26` | Hybrid `(+, ^)` biases, Wallén carry laws, `Z/2^k Z` residue homs, zero-corr involutions, `R+` alignment, integral invariance |
| 3 | [lean/Sha256NeuralARX.lean](../lean/Sha256NeuralARX.lean) | `17` | Neural-extracted `lc_w0124` 2..5R zero-leaks, `w0_lsb1` carry firewalls, `addIV` output dual-elimination |
| **All** | **Cumulative Total** | **`152`** | **0 `sorry`, 0 custom axioms, 0 cross-file duplicates** |

---

## 3. Track-by-Track Audited Results

### 3.1 Matching-with-Precomputations (MwP) Bicliques
- **Independent Verifier:** [verifiers/mwp_biclique_verify.py](../verifiers/mwp_biclique_verify.py) (`--self-test` PASS: 1 positive `R = 42 @ 2^253.9475` + 5 adversarial rejections, including a degenerate middle-bit equation checking bit 7).
- **Certificate Verification:** Independently verified all **20 / 20** certificates in [mitm_certs_v3/](../mitm_certs_v3) using full 32-bit `Z3 BitVec(32)` verification (cancellation DAG invariance, basis/inductive `W_blue_masks` & `W_red_masks`, biclique differential independence, every `skip` / `E_only` / `H_via_T1` step inside the cone of influence of `E[v]`, algebraic matching identity, and a variability check for each of the 32 bits while holding prior equations and the other 31 bits fixed), empirical `fips_ref.py` instantiation trials, and step-normalized accounting under the match-probability assumption in §4.2 (`c_cond = 0`, `C_total < 2^256`):
  - **`splice_and_cut` (`12` certs, `d_B = 8, d_R = 8, m = 32, k_bc = 4` at `[13..16]`)**: `R = 42` (`2^252.8341`, `recomp = 4.5`), `R = 43` (`2^253.0805`), `R = 44` (`2^253.2820`), `R = 45` (`2^253.4514`), `R = 46` (`2^253.6773`), `R = 48` (`2^253.9009`), `R = 50` (`2^254.0798`), `R = 52` (`2^254.2273`), `R = 54` (`2^254.3517`), `R = 56` (`2^254.4583`), `R = 60` (`2^254.6323`), and **`R = 64` ([v3_mwp_sc_r64.json](../mitm_certs_v3/v3_mwp_sc_r64.json), `recomp = 2.0 + 25.0 = 27.0`, `2^254.7690`)**.
  - **`standard_iv` Fixed-`H0` (`8` certs, `d_B = 8, d_R = 8, m = 32, k_bc = 0`, match `E[20]`)**: `R = 42` (`2^254.9414`) through **`R = 52` ([v3_mwp_std_r52.json](../mitm_certs_v3/v3_mwp_std_r52.json), `recomp = 3.0 + 27.0 = 30.0`, `2^255.2162`)**.

### 3.2 Neural Distinguisher -> Lean 4 Symbolic Laws
- **Published Artifacts:** [lean/Sha256NeuralARX.lean](../lean/Sha256NeuralARX.lean) (saliency/training scripts and raw `.npz` dumps kept in the private research repo).
- **Held-Out & Independent Fresh-Seed Verification:**
  - Single-word `w0_msb1` and `w0_lsb1`, plus 2-word `w0_w4_msb1`, all hit the `r = 7` ceiling (`0.52369`, `0.51763`, `0.52443` in `eval_summary.json`; independently confirmed at `N = 100,000` with `z = 14.3` for `w0_w4_msb1_r7` and `z = 8.3` for `w0_lsb1_r7`; `r = 8` is null).
  - The 4-word local collision `lc_w0124` (`dW[0]=0x80000000, dW[1]=0x82100040, dW[2]=0x80000000, dW[4]=0x80000000`) extends the neural frontier by `+2` rounds: `r = 8` (`0.52714, z = 17.16` in `eval_summary.json`; **`0.52850, z = 18.0`** on independent `N = 100,000` NumPy/`fips_ref` tests) and `r = 9` (`0.51265, z = 8.00` in `eval_summary.json`; **`0.50877, z = 11.1`** and **`0.51024, z = 12.96`** on two independent `N = 400,000` fresh-seed evaluations; `r = 10` is null `0.50056, z = 0.35`).
- **Symbolic Laws:** Gradient/ablation saliency isolated `d_mod[H]` vs `d_xor[H]` (due to `addIV` carry distortion) and `E_2..E_5` carry-aligned cancellations (`lc_2r_ae2_low7_zero_leak`, `lc_2r_e2_low20_zero_leak_b6_align`, `lc_r5_efgh_clean_4words`, etc.), all proved in [lean/Sha256NeuralARX.lean](../lean/Sha256NeuralARX.lean) (`17 / 17` theorems in `5.59s`).

### 3.3 Hybrid Walsh-Hadamard & 2-Adic Spectral Analysis
- **Published Artifacts:** [lean/Sha256SpectralARX.lean](../lean/Sha256SpectralARX.lean) (`spectral_arx.py` and raw spectral arrays kept in the private research repo).
- **Private Empirical Verification Summary (`N = 131,072`, `add_iv = True`, internal benchmark harness):**
  - **Hybrid `(+, ^)` vs Pure-XOR (`r = 7`)**: `W[0]`-hybrid correlation **`0.5070` (`z = 183.5`)** vs pure-XOR `-0.0515` (`~9.8x` correlation gain; `262,144`-sample run gave `0.5053` vs `-0.0545`).
  - **Hybrid Rotational-Modular `R+` (`r = 5, rot_k = 1`)**: **`0.4420` (`z = 160.0`)** (vs pure RX `0.0575`).
  - **Local-Collision Differential (`r = 10`, `dW[0]=0x80000000, dW[1]=0x7defffc0` mod-add)**: **`-0.02634` (`z = -9.5`)** (`-0.03130, z = -16.03` on `262,144` samples).
  - **Feed-Forward 2-Adic Immunity (`r = 12`, `dW[8] = 0x00000100`)**: `exact_H_mod_diff_rate = 1.0` vs `exact_H_xor_diff_rate = 0.4986`.
  - **Integral vs 2-Adic Coset (`r = 5`, `128 x 1024`)**: **`128 / 128`** GF(2) subspace zero-sum bases on `H[7][0]`.
  - **Lean 4:** `26 / 26` theorems verified in `3.48s` (`0` sorry, clean axioms, `0` duplicates).

### 3.4 Multi-Window SFS Collisions
- **Published Artifact:** [artifacts/collisions_v2/r27_sanity.json](../artifacts/collisions_v2/r27_sanity.json) (CNF generators/scanners kept in the private research repo).
- **Verified Results:**
  - Reproduced and dual-verified (`fips_ref.py` + C reference) the `r = 27` SFS collision (`digest = c1e5cf49ac0755be3d80be5699fed56c5a8dbb5a73d99d8e091250693c61d5be`).
  - Multi-window `r = 28` scans found **4** exact 2-copy `(W1, W2)` realizable tail/prefix 1-LC schedules (led by `[15, 27]`, `act=10, hw=76`) and **24** compact 2-LC schedules (led by `[7, 15] + [18, 27]`, `hw=92`), while refuting signed-only artifact `[12, 22]` in exact 2-copy `W`.
  - Across `20` logged runs (`1 SAT` at `r = 27`, `2 TIMEOUT` at `r = 27`, `2 UNSAT` + `15 TIMEOUT` at `r = 28` under `<= 50s` solver caps), `r = 28` remained unsolved (**`r* = 27` maintained**).

---

## 4. Honest Cryptanalytic Scope, Limitations & Caveats

1. **`splice_and_cut` Compression Pseudo-Preimage vs. Fixed-`H0` & Padded Preimages:**
   - All `R = 42..64` certificates in `v3_mwp_sc_r*.json` are **compression-function pseudo-preimages** (`Compress(S[0], M) = target` where `S[0]` varies with Red variables), **not** fixed-`H0` Merkle–Damgård padded preimages.
   - Generic conversion from a `2^k` pseudo-preimage to a fixed-IV preimage requires `k < 254` (`2^{128 + k/2 + 1} < 2^{256}`). Thus `R = 42..48` (`2^252.83..2^253.90 < 2^254`) cross the generic conversion threshold, whereas **`R = 50..64` (`2^254.08..2^254.77`) are compression-function pseudo-preimages only and do NOT break fixed-IV 64-round SHA-256 preimage resistance below `2^256`**.
   - Fixed-`H0` (`standard_iv`, `v3_mwp_std_r*.json`) reaches `R = 52` (`2^255.2162 < 2^256`) on unpadded single-block compression; Merkle–Damgård padding (`0x80 || 0..0 || len`) would impose additional constraints on `W[14..15]`.
2. **Theoretical `R = 64 @ 2^254.77` Complexity vs. Practical Brute Force & Operation Granularity:**
   - For the 64-round compression pseudo-preimage, the model estimates `2^254.7690` evaluations. Dividing the `2^256` baseline by this estimate gives a speedup of about 2.35×. The false-match term assumes that two unrelated candidates agree on the 32-bit match with probability `2^-32`. For each bit, Z3 finds a pair of assignments that differs on that bit while the other 31 bits stay fixed. This establishes per-bit variability. The speedup estimate depends on the separate assumption about match frequency.
   - The round-normalized accounting matches standard Khovratovich–Rechberger–Savelieva (KRS11) MwP granularity: message-schedule expansion overhead and `2^8`-entry lookup memory accesses are amortized within `0.5` / `1.0` round-step weights rather than counted as separate gate-level operations.
3. **Distinguisher Horizon (`r = 9..10` vs. `64`):**
   - On `lc_w0124_r9`, the true held-out accuracy sits near `~51.0%` (`~6.4 sigma` expected at `N = 100,000`, explaining why one `100k` fresh seed gave `0.50868, z = 5.49` while `eval_summary.json` gave `z = 8.00` and two `400k` fresh evaluations gave `z = 11.1` and `z = 12.96`); `r = 10` neural is indistinguishable from random (`z = 0.35`).
   - Statistical local-collision distinguishers (`spectral-arx`) reach `r = 10` (`z = -9.5` to `-16.0`), leaving **`+54` rounds** of security margin to full 64-round SHA-256.
4. **SFS Collision Scope (`r* = 27` in Our SAT Runs vs. Published 39-Step Literature Record):**
   - Strict SFS (`IV1 == IV2`) prohibits `dIV` absorption of `dW[0..3]`, and decoupling Stage-1 signed `A/E` trails from 2-copy `W` realizability left our automated SAT runs at `r* = 27` (`r = 28`: `0 SAT`, `2 UNSAT / 15 TIMEOUT` under `<= 50s` caps).
   - **Literature Context:** This `r = 27` witness is strictly a reproducible SAT sanity benchmark and does **not** set the security margin of SHA-256. The published state of the art for SHA-256 semi-free-start collisions is **39 steps** (Yingxin Li, Fukang Liu, and Gaoli Wang, *"New Records in Collision Attacks on SHA-2"*, [IACR Cryptology ePrint Archive 2024/349](https://eprint.iacr.org/2024/349), improving on the 38-step SFS collision from EUROCRYPT 2013), leaving 25 steps of margin to full 64-round SHA-256 in the public literature.
