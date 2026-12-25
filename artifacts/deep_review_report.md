# Independent Adversarial Deep Review (Round 2 Re-Review): `latecert-frontier` (`LateCert`, `arXiv:2611.21496v1`)

## Overall Verdict: **`ACCEPT`**

---

## Executive Summary

All Round 1 findings (`1 CRITICAL`, `4 MAJOR`, `5 MINOR`) have been independently re-audited read-only against the updated Lean `4.37.0` sources, Python zero-MC 4-QP engine, test suites, JSON receipts, SVGs, and publication metadata. Every blocking and major issue has been cleanly remediated and verified live:

- **Lean `4.37.0` Pure-`Init` Kernel Audit:** `lean/VerifyAxioms.lean` (`rc = 0`, `-D warningAsError=true -D warn.sorry=true`) exhaustively pins all **108/108** project-owned public theorems (`58` domain + `50` `RatQAlgebra`; `20` zero-axiom `[]`, `88` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`; `+ 254` vendored `ConstellationCore v1.5.0` canon = **362** public theorems). `lean/Challenge.lean` (`rc = 0`) restates **27** anonymous examples and pins **54** headline theorems (`16 []`, `38 [propext]`). All **8/8** lowercase negative controls (`lean/neg/neg_01..08.lean`) fail strictly via genuine Lean kernel `decide` refutation (`rc = 1`).
- **Python Engine, Tests & Lint:** `ruff check --no-cache python/ scripts/ tests/` passes with `0` diagnostics and `pytest tests/ -v -p no:cacheprovider` passes **11/11** (`0` failures), including the new Appendix A Table 2 narrow-gap regression test and genuine `RT3` CLR-rejects / AR-accepts separation at `scale = 1/120`.
- **Appendix A Table 2 Verification:** Independent 1,001-point dense-grid verification across 6 Table 2 regimes (`A>0 mu_fs>0`, `A>0 mu_fs<0`, `A<0 H>0 narrow`, `A<0 H<0 two-interval`, `A<0 Delta<=0`, and `boundary_00`) confirmed **`0` disagreements**, accurately resolving the narrow `[0.002763, 0.022237]` rejection gap (`[[-1.0, 0.002763], [0.022237, 1.0]]`) and returning exact `g_region` and `ar_ci` intervals.
- **Receipts, Dual-TCB & Channel-1 Parity:** `comparator.json` and `comparator/latecert.json` match byte-for-byte (`54` theorems, `21/21` `file_sha256` exact matches); `artifacts/trust_boundary_report.json` matches live `scripts/trust_audit.py` and `artifacts/verify_all_report.json` (`40 / 4,985` project-owned LOC = **`0.8024% <= 5.00%`** ex-vendor; `9,094` full-repo LOC = `0.4399%`; `0`-LOC Lean delta vs `artifacts/rc_trust_boundary_receipt.json` at `6,582` Lean LOC); and live strictly read-only (`?mode=ro`) execution of `scripts/channel1_connectome_late_audit.py` matches `artifacts/channel1_late_audit.json` byte-for-byte with zero workstation-path leaks and 100% LF hygiene.

---

## Round 1 Remediation Verification Checklist

| ID | Severity | Round 1 Finding | Round 2 Status | Direct Verification Evidence |
| :---: | :---: | :--- | :---: | :--- |
| **C1** | `CRITICAL` | `pytest` failed (`10/11`) on `docs/REPORT.md` theorem-FQN regex matching 3-segment module names | **VERIFIED FIXED** | `tests/test_latecert.py` tightened to 4-segment `LateCert\.Proofs\.[A-Za-z0-9_]+\.[A-Za-z0-9_']+`; live `pytest tests/ -v -p no:cacheprovider` passes **11/11** (`0` failures) |
| **M1** | `MAJOR` | `clr_confidence_set_binary` used 81-pt uniform grid (missing `[0.0030, 0.0220]` gap) and lacked `ar_ci` | **VERIFIED FIXED** | `_closed_form_g_table2` implements all 10 rows of Appendix A Table 2 (`arXiv:2611.21496v1`); `clr_confidence_set_binary` runs dyadic search + bisection + returns `g_region` & `ar_ci`; regression test in `tests/test_latecert.py` passes and independent 6-regime dense check yields `0` disagreements |
| **M2** | `MAJOR` | `RT3` claimed CLR rejects at `scale = 1/40` where `res.reject == False` | **VERIFIED FIXED** | `tests/test_red_team.py::test_rt3_boundary_power_gain_over_ar_w3` updated to `scale = 1/120`, asserting `ar_stat == 3.2` (`ar_reject is False`), `lr_stat == 14.4` (`4.5x` lift), and `res.reject is True`; `docs/REPORT.md` synchronized |
| **M3** | `MAJOR` | `formalization.yaml`, `.zenodo.json`, `CITATION.cff` overclaimed Lean formalization of Proposition 1 | **VERIFIED FIXED** | Proposition 1 claim removed from all metadata files (`formalization.yaml`, `.zenodo.json`, `CITATION.cff`, `codemeta.json`), explicitly separating Lean 4.37.0 algebraic certification from the Python Proposition 3 / Appendix A Table 2 runtime implementation |
| **M4** | `MAJOR` | Unconnected Pillar-4 CI-containment chain and uncoupled P4 conjuncts in `latecert_five_pillar_crown` | **VERIFIED FIXED** | Added `sec24_constrained_estimator_min_in_ci` in `lean/LateCert/Proofs/ConstrainedLrAndCi.lean` proving `evalLrStat qNull (Q t1 t0 tfs) <= cv` and `checkInCi ... = true` from `InBinaryKitagawa t1 t0 tfs` + `hNullMin`; `latecert_five_pillar_crown` in `lean/LateCert/Proofs/Compositional.lean` wires `eq10_lr_nonneg_from_subset_min` + `sec24_constrained_estimator_min_in_ci` directly and drops redundant `hM`/`hpos` hypotheses |
| **m1** | `MINOR` | Scale-dependent `det3 > 1e-18` falsely flagged SPD matrices at large `n` | **VERIFIED FIXED** | `_is_spd_3x3_float` uses trace-normalized Sylvester leading principal minors; verified `sigma_spd == True` at `n = 640,000` (`det_sigma = 5.960e-19`) |
| **m2** | `MINOR` | Pillar 3 `evalSchurCov12`/`evalSchurCov13` skipped symmetric bilinear expansion | **VERIFIED FIXED** | Added `evalBilin3` (`lean/LateCert/Spec/SchurSufficientStat.lean`) and `lemma1_schur_bilinear_orthogonality` (`lean/LateCert/Proofs/SchurSufficientStat.lean`) proving full 3x3 expansion for `k = 2, 3` |
| **m3** | `MINOR` | `W2` lacked Lean global QP optimality proof; `REPORT.md` AR-dominance scope wording; crown redundancy | **VERIFIED FIXED** | Proved `witness_W2_global_min_sq_dist` (`>= 1/50` over all `m` in `M` via `2(u^2+v^2) = (u-v)^2 + (u+v)^2`) in `lean/LateCert/Proofs/KitagawaPolyhedron.lean`; clarified `Q_null >= AR` (`LR >= AR` when `mu_hat` in `M`) in `docs/REPORT.md`; removed redundant crown hypotheses |
| **m4** | `MINOR` | Missing SPD guards on QP solvers; `diagnose_continuous_partition` ignored out-of-range `y` and `n*(1-p)` | **VERIFIED FIXED** | Added Sylvester SPD guards `_check_spd_3x3_exact` and `_is_spd_3x3_float` (verified both reject indefinite matrices with `ValueError`); `diagnose_continuous_partition` checks `n_z * p_hat >= 30`, `n_z * (1 - p_hat) >= 30`, and flags `out_of_range_count > 0` (`OUT_OF_RANGE_OUTCOMES_DETECTED`) |
| **m5** | `MINOR` | Dual Zenodo DOI citation style for `ConstellationCore v1.5.0` across docs/metadata | **VERIFIED FIXED** | Harmonized Version DOI (`10.5281/zenodo.25631974`) and Concept DOI (`10.5281/zenodo.25448872`) across `README.md`, `docs/REPORT.md`, `docs/TRUSTED_BASE.md`, `formalization.yaml`, and `.zenodo.json` |

---

## Remaining Findings

- **`CRITICAL`:** `NONE`
- **`MAJOR`:** `NONE`
- **`MINOR` (non-blocking cosmetic observations only):**
  1. In `lean/LateCert/Proofs/Compositional.lean` (lines 24 and 41), the comment on `latecert_five_pillar_crown` refers to `"bilinear Schur orthogonality"`, whereas that conjunct invokes `lemma1_schur_orthogonality` (`lemma1_schur_bilinear_orthogonality` is independently proved in `lean/LateCert/Proofs/SchurSufficientStat.lean` and pinned in both `lean/VerifyAxioms.lean` and `lean/Challenge.lean`).
  2. `artifacts/constellation_core_pin.json` locks `version`, `tag`, `tag_commit`, `bytes`, `loc`, and `sha256` without optional `version_doi`/`concept_doi` fields (both DOIs are already harmonized across all human-facing and archival metadata files).

---

## Final Seal Readiness Summary

All Lean `4.37.0` proofs (`108` owned / `362` total theorems, `54` Palomar `Challenge.lean` pins, `8/8` failing `lean/neg/` controls), `144/144` exact rational golden vectors (`744` scalar comparisons, `0.0` drift), Appendix A Table 2 / Proposition 3 zero-MC 4-QP Python engine, `11/11` pytest suite, `0`-issue `ruff` check, Anti-Goodhart Dual-TCB boundary (`0.8024% <= 5.00%` ex-vendor), read-only Channel-1 Connectome audit, and documentation/metadata cross-checks pass cleanly. Ready for final pre-publish gate and local seal.
