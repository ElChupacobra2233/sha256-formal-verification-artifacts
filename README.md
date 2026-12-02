# SHA-256 Formal Verification Artifacts

Independently verifiable **Lean 4** (`BitVec 32`), **Z3 SMT** (`BitVec(32)`), and **FIPS 180-4** cryptanalytic proof artifacts for SHA-256.

> This public repository releases the machine-checkable proof files, certificates, collision witness, audit summary, and standalone verifiers under the [MIT License](LICENSE). The automated search, conjecture-mining, GPU neural/spectral training, and SAT generation engines remain in a separate private repository.

> **Scope of the 2.35× estimate.** For a 64-round compression-function pseudo-preimage, the cost model estimates `2^254.7690` evaluations. The resulting 2.35× speedup over the `2^256` baseline assumes that an unrelated pair agrees on the 32-bit match with probability `2^-32`. Z3 checks that each bit can change while the other 31 stay fixed. The frequency of matches remains a separate assumption.
>
> The `splice_and_cut` estimates cover `R = 42..64` with a variable initial state. The fixed-`H0` results cover unpadded compression through `R = 52` (`2^255.2162` under the model). Full 64-round fixed-IV SHA-256 preimage and collision resistance remain unbroken. Our semi-free-start collision witness covers 27 rounds. Li, Liu, and Wang published a 39-step witness. [Published witness](https://eprint.iacr.org/2024/349) · [Scope and assumptions](reports/FINAL_REPORT_V3.md)

---

## Verified Summary

| Artifact Set | Verified Count & Scope | Independent Check |
|---|---|---|
| **Lean 4 `BitVec 32` Proofs** ([lean/](lean)) | **152 theorems** across 4 modules (`50 + 59 + 26 + 17`), **0 `sorry`**, **0 `sorryAx`**, **0 custom axioms**, **0 duplicates** | `lean lean/Sha256*.lean` |
| **Z3 MwP Biclique Certificates** ([mitm_certs_v3/](mitm_certs_v3)) | **20 / 20 PASS** under **full 32-bit** Z3 verification (`12` `splice_and_cut` `R = 42..64`, `8` `standard_iv` `R = 42..52`) + **5 adversarial rejections** | `python verifiers/mwp_biclique_verify.py --self-test --all` |
| **27-Round SFS Collision Witness** ([r27_sanity.json](artifacts/collisions_v2/r27_sanity.json)) | Independently recomputed 27-round SFS collision (`M1 != M2`, `digest = c1e5cf49ac0755be3d80be5699fed56c5a8dbb5a73d99d8e091250693c61d5be`) | Verified via [verifiers/verify_all.py](verifiers/verify_all.py) & [verifiers/fips_ref.py](verifiers/fips_ref.py) |

### Lean 4 Modules Included

| Module | Theorems | Scope |
|---|---:|---|
| [lean/Sha256ARX.lean](lean/Sha256ARX.lean) | 50 | Core FIPS 180-4 ARX primitives, round bijections, carry/XOR bounds |
| [lean/Sha256AutoARX.lean](lean/Sha256AutoARX.lean) | 59 | Partial-target backward couplings, CSA trees, 1..5R carry-firewalls & zero-leak differentials |
| [lean/Sha256SpectralARX.lean](lean/Sha256SpectralARX.lean) | 26 | Hybrid `(+, XOR)` biases, Wallén carry laws, `Z/2^k Z` residue homomorphisms, zero-correlation involutions, `R+` alignment |
| [lean/Sha256NeuralARX.lean](lean/Sha256NeuralARX.lean) | 17 | Neural-extracted `lc_w0124` 2..5R zero-leaks, `w0_lsb1` carry firewalls, `addIV` output dual-elimination |

---

## Quick Verification

Requires **Python 3.10+** with `z3-solver` (`pip install z3-solver`), and **Lean 4** (`lean` supporting `Std.Tactic.BVDecide`) to type-check the `.lean` modules.

### One-Command Full Verification

Run all published checks (FIPS 180-4 oracle self-tests with C/OpenSSL `hashlib.sha256` cross-checks, full 32-bit Z3 MwP verifier self-tests + all 20 certificates, 27-round SFS collision recomputation, and all 4 Lean 4 modules when `lean` is on `PATH` or passed via `--lean-bin`):

```bash
python verifiers/verify_all.py
# Or specify Lean 4 explicitly if not on PATH:
python verifiers/verify_all.py --lean-bin /path/to/lean
```

### Individual Component Commands

1. **Type-check all 152 Lean 4 theorems:**
   ```bash
   lean lean/Sha256ARX.lean
   lean lean/Sha256AutoARX.lean
   lean lean/Sha256SpectralARX.lean
   lean lean/Sha256NeuralARX.lean
   ```

2. **Verify the standalone FIPS 180-4 reference oracle (NIST vectors + invertibility + 79 C/OpenSSL `hashlib.sha256` cross-checks):**
   ```bash
   python verifiers/fips_ref.py --self-test
   ```

3. **Run the verifier self-tests and check the 20 published certificates.** The `--all` option requires the 12 splice-and-cut and eight standard-IV files listed by the verifier. It reports missing or unexpected JSON files and checks each certificate's mode and round count against its filename.
   ```bash
   python verifiers/mwp_biclique_verify.py --self-test --all
   ```

---

## License

Published under the [MIT License](LICENSE).
