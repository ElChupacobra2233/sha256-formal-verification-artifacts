# SHA-256 Formal Verification Artifacts

Independently verifiable **Lean 4** (`BitVec 32`), **Z3 SMT** (`BitVec(32)`), and **FIPS 180-4** cryptanalytic proof artifacts for SHA-256.

> This public repository releases the machine-checkable proof files, certificates, collision witness, audit summary, and standalone verifiers under the [MIT License](LICENSE). The automated search, conjecture-mining, GPU neural/spectral training, and SAT generation engines remain in a separate private repository.

> **Security & Scope Note:** Full 64-round fixed-IV SHA-256 preimage and collision resistance remain unbroken. The `R = 42..64` `splice_and_cut` certificates (`2^252.8341..2^254.7690`) are compression-function pseudo-preimages (~`2.35x` theoretical speedup over `2^256` at `R = 64`), not fixed-`H0` padded preimages; fixed-`H0` unpadded MwP reaches `R = 52` (`2^255.2162`); and semi-free-start collisions reach `r = 27` rounds (`+37` rounds of margin to full SHA-256). See [reports/FINAL_REPORT_V3.md](reports/FINAL_REPORT_V3.md) for full caveats.

---

## Verified Summary

| Artifact Set | Verified Count & Scope | Independent Check |
|---|---|---|
| **Lean 4 `BitVec 32` Proofs** ([lean/](lean)) | **152 theorems** across 4 modules (`50 + 59 + 26 + 17`), **0 `sorry`**, **0 `sorryAx`**, **0 custom axioms**, **0 duplicates** | `lean lean/Sha256*.lean` |
| **Z3 MwP Biclique Certificates** ([mitm_certs_v3/](mitm_certs_v3)) | **20 / 20 PASS** (`12` `splice_and_cut` `R = 42..64`, `8` `standard_iv` `R = 42..52`) + **4 adversarial rejections** | `python verifiers/mwp_biclique_verify.py --all` |
| **27-Round SFS Collision Witness** ([r27_sanity.json](artifacts/collisions_v2/r27_sanity.json)) | Dual-verified 27-round semi-free-start collision (`digest = c1e5cf49ac0755be3d80be5699fed56c5a8dbb5a73d99d8e091250693c61d5be`) | Verified against [verifiers/fips_ref.py](verifiers/fips_ref.py) |

### Lean 4 Modules Included

| Module | Theorems | Scope |
|---|---:|---|
| [lean/Sha256ARX.lean](lean/Sha256ARX.lean) | 50 | Core FIPS 180-4 ARX primitives, round bijections, carry/XOR bounds |
| [lean/Sha256AutoARX.lean](lean/Sha256AutoARX.lean) | 59 | Partial-target backward couplings, CSA trees, 1..5R carry-firewalls & zero-leak differentials |
| [lean/Sha256SpectralARX.lean](lean/Sha256SpectralARX.lean) | 26 | Hybrid `(+, XOR)` biases, Wallén carry laws, `Z/2^k Z` residue homomorphisms, zero-correlation involutions, `R+` alignment |
| [lean/Sha256NeuralARX.lean](lean/Sha256NeuralARX.lean) | 17 | Neural-extracted `lc_w0124` 2..5R zero-leaks, `w0_lsb1` carry firewalls, `addIV` output dual-elimination |

---

## Quick Verification

Requires **Lean 4** (`lean` supporting `Std.Tactic.BVDecide`) and **Python 3.10+** with `z3-solver` (`pip install z3-solver`).

1. **Type-check all 152 Lean 4 theorems:**
   ```bash
   lean lean/Sha256ARX.lean
   lean lean/Sha256AutoARX.lean
   lean lean/Sha256SpectralARX.lean
   lean lean/Sha256NeuralARX.lean
   ```

2. **Verify the standalone FIPS 180-4 reference oracle:**
   ```bash
   python verifiers/fips_ref.py --self-test
   ```

3. **Run adversarial self-tests & verify all 20 MwP biclique certificates in Z3:**
   ```bash
   python verifiers/mwp_biclique_verify.py --self-test
   python verifiers/mwp_biclique_verify.py --all
   ```

---

## License

Published under the [MIT License](LICENSE).
