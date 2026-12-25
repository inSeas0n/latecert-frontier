# LateCert Trusted Computing Base & Anti-Goodhart Dual-TCB Audit

**Date:** `2026-12-25` · **Version:** `1.0.0` · **Policy:** Anti-Goodhart Dual-TCB (`anti_goodhart_vendor_excluded = true`, Tier-1 ceiling `<= 5.00%` ex-vendor)

---

## 1. Five-Strata Disjoint LOC Partition (`artifacts/trust_boundary_report.json`)

To prevent Goodhart inflation of the Tier-1 specification denominator via large vendored libraries, `scripts/trust_audit.py` enforces the `<= 5.00%` human-audit ceiling strictly over **project-owned code** (`Strata 1–4 = 4,985 LOC`), while reporting the verbatim vendored proof canon (`Stratum 5 = 4,109 LOC`) transparently in the full-repository sum:

| Stratum | Scope | Files | Stripped Code LOC | Share of Project-Owned | Share of Full Repo |
| :---: | :--- | :---: | :---: | :---: | :---: |
| **1** | **Tier-1 Normative Spec** (`lean/LateCert/Spec/SecuritySpec.lean`) | 1 | **40** | **0.8024%** (`<= 5.00%`) | 0.4399% |
| **2** | **Tier-2 Executable Models** (`lean/LateCert/Spec/{P1..P5}.lean`) | 5 | **171** | 3.4303% | 1.8804% |
| **3** | **Disjoint Lean Proofs & Harnesses** (`Proofs/`, `RatQAlgebra`, `Challenge`, `VerifyAxioms`, `EmitGoldenVectors`, `LateCert`) | 11 | **2,262** | 45.3761% | 24.8735% |
| **4** | **Safe Host Python** (`python/`, `scripts/`, `tests/`) | 8 | **2,512** | 50.3912% | 27.6226% |
| — | **Project-Owned Subtotal (`Strata 1–4`, Ex-Vendor Denominator)** | **25** | **4,985** | **100.0000%** | **54.8164%** |
| **5** | **Vendored Proof Canon** (`lean/Vendor/ConstellationCoreSingle.lean` `v1.5.0`) | 1 | **4,109** | *excluded* | 45.1836% |
| — | **Full Repository Total (`Strata 1–5`, excl. `lean/neg/`)** | **26** | **9,094** | — | **100.0000%** |

- **Transitive Tier-1 Import Closure:** `lean/LateCert/Spec/SecuritySpec.lean` imports **only** `Vendor.ConstellationCoreSingle` (zero imports from any Tier-2 module), so its transitive project-owned Tier-1 closure is identically **40 LOC** (`0.8024% <= 5.00%`).
- **Lean Holes & Forbidden Python Calls:** `0` `sorry`/`sorryAx`/`admit`/`native_decide`; `0` `eval`/`exec`/`__import__`/`os.system`/`os.popen`/`pickle.loads`/`shell=True`.
- **Hard-Negative Scanner Self-Tests (`scripts/trust_audit.py self-test`):** **6/6 PASS** (`anti_goodhart_vendor_excluded`, `reject_lean_sorry_after_string_double_dash`, `reject_lean_sorry_after_quote_char_literal`, `reject_lean_hole_after_primed_ident`, `reject_python_eval_after_string_literal`, `accept_benign_python_string_literal`).

---

## 2. Exact Per-File LOC Breakdown

| File | Stratum | Code LOC |
| :--- | :--- | :---: |
| `lean/LateCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | 40 |
| `lean/LateCert/Spec/KitagawaPolyhedron.lean` | Stratum 2 (Tier-2 Model) | 40 |
| `lean/LateCert/Spec/WeakIvLinearNull.lean` | Stratum 2 (Tier-2 Model) | 17 |
| `lean/LateCert/Spec/SchurSufficientStat.lean` | Stratum 2 (Tier-2 Model) | 82 |
| `lean/LateCert/Spec/ConstrainedLrAndCi.lean` | Stratum 2 (Tier-2 Model) | 13 |
| `lean/LateCert/Spec/Channel1Bridge.lean` | Stratum 2 (Tier-2 Model) | 19 |
| `lean/LateCert.lean` | Stratum 3 (Disjoint Proofs) | 14 |
| `lean/LateCert/RatQAlgebra.lean` | Stratum 3 (Disjoint Proofs) | 330 |
| `lean/LateCert/Proofs/KitagawaPolyhedron.lean` | Stratum 3 (Disjoint Proofs) | 502 |
| `lean/LateCert/Proofs/WeakIvLinearNull.lean` | Stratum 3 (Disjoint Proofs) | 105 |
| `lean/LateCert/Proofs/SchurSufficientStat.lean` | Stratum 3 (Disjoint Proofs) | 406 |
| `lean/LateCert/Proofs/ConstrainedLrAndCi.lean` | Stratum 3 (Disjoint Proofs) | 110 |
| `lean/LateCert/Proofs/Channel1Bridge.lean` | Stratum 3 (Disjoint Proofs) | 56 |
| `lean/LateCert/Proofs/Compositional.lean` | Stratum 3 (Disjoint Proofs) | 62 |
| `lean/Challenge.lean` | Stratum 3 (Disjoint Proofs) | 218 |
| `lean/VerifyAxioms.lean` | Stratum 3 (Disjoint Proofs) | 109 |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Disjoint Proofs) | 350 |
| `python/__init__.py` | Stratum 4 (Safe Host Python) | 0 |
| `python/late_clr.py` | Stratum 4 (Safe Host Python) | 1,065 |
| `scripts/build_comparator.py` | Stratum 4 (Safe Host Python) | 99 |
| `scripts/channel1_connectome_late_audit.py` | Stratum 4 (Safe Host Python) | 208 |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host Python) | 354 |
| `scripts/verify_all.py` | Stratum 4 (Safe Host Python) | 372 |
| `tests/test_latecert.py` | Stratum 4 (Safe Host Python) | 300 |
| `tests/test_red_team.py` | Stratum 4 (Safe Host Python) | 114 |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon `v1.5.0`) | 4,109 |

---

## 3. Reconciliation with `rc trust-audit boundary` & `reuse-audit`

- **`rc trust-audit boundary . --exclude-dir neg --pretty` (`artifacts/rc_trust_boundary_receipt.json`):**
  - Verdict: `PASS_BOUNDARY_WITHIN_BUDGET`, `beta_audit = 0.0%`, `sorry_count = 0`, `boundary_loc = 0`, `files_scanned = 26`.
  - **Lean LOC:** `rc` reports `6,582` machine-verified Lean LOC vs. `40 + 171 + 2,262 + 4,109 = 6,582` in `scripts/trust_audit.py` (**`0`-LOC delta**).
  - **Python LOC:** `rc` reports `2,503` safe-host Python LOC vs. `2,512` in `scripts/trust_audit.py` (`9`-LOC delta arising from multi-line string literals vs. standalone docstring stripping).
- **`rc trust-audit reuse-audit --require-core-pin --strict` (`artifacts/rc_reuse_audit_receipt.json`):**
  - `pin_status = PIN_VERIFIED`, `version = 1.5.0` (Version DOI `10.5281/zenodo.25631974`, Concept DOI `10.5281/zenodo.25448872`), `sha256 = 81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`, `total_canon_refs = 28` across 4 pillars (`RatQ` 15, `CertComb` 6, `LinAlg` 4, `WireJson` 3), `duplicate_candidate_count = 0`.

---

## 4. Modeling Boundaries & Explicit Assumptions

1. **Exact Rational Algebraic Core vs. Float64 Quantile Evaluation:** All Lean 4.37.0 theorems (`108` public theorems) and `python/late_clr.py`'s exact oracle (`solve_binary_qp_exact`, Kitagawa checks, Schur $`A/B/C`$ matrices, and `144` golden vectors) execute in exact division-free rational arithmetic (`ConstellationCore.RatQ` / Python `fractions.Fraction`). Normal CDF $`\Phi(z)`$, quantile inversion $`\Phi^{-1}(p)`$, and Appendix A Table 2 + dyadic/bisection confidence-set inversion in `clr_test_binary` / `clr_confidence_set_binary` execute in IEEE-754 float64 (`norm_cdf(norm_ppf(p))` roundtrip error `< 1e-13`), inheriting standard finite-sample asymptotic normality caveats from Theorem 2 of `arXiv:2611.21496v1`.
2. **Continuous Outcome Partitioning:** Per Sec. 2.2.3 of `arXiv:2611.21496v1`, the partitioned continuous test enforces a finite subset of the infinitely many Kitagawa inequalities and checks both $`n_z \hat{p} \ge 30`$, $`n_z (1 - \hat{p}) \ge 30`$, and out-of-range outcomes (`checkSmallCellHealthy`, `diagnose_continuous_partition`) to flag sparse regimes where normal approximation degrades.
3. **Asymptotic Size vs. Finite-Sample Coverage:** Lean formalizes the exact finite-dimensional polyhedral, linear-null, bilinear Schur-orthogonality, QP-nesting, and end-to-end estimator CI-containment algebra; Gaussian probability size control (Proposition 1), uniform asymptotic size convergence (Theorem 2 via Painlevé–Kuratowski set convergence), and empirical sample covariance regularization (Appendix B) are scoped to the analytical reference (`arXiv:2611.21496v1`) and validated empirically via `python/late_clr.py` and the 4-class red-team suite.
4. **Channel-1 Read-Only Boundary:** `scripts/channel1_connectome_late_audit.py` opens `ev_calibration.sqlite` strictly via SQLite URI `?mode=ro` (`zero_external_writes = true`, `0 B` GPU) and flags every sparse cohort (`min_cell_count < 30`) or singular sample covariance transparently rather than fabricating regularizations.
