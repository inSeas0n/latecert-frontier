# LateCert Technical Report: Pure-Init Lean 4.37.0 Polyhedral LATE Restrictions & Weak-IV-Safe Zero-MC CLR Inference (`arXiv:2611.21496`)

**Author:** Jordan D. Endres (Independent Researcher, Madison, WI; ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X); [`jordanendres.com`](https://jordanendres.com)) · **AI Assistance:** Antigravity (`Gemini 4 Neon (XHigh)`) · **Date:** `2026-12-25` · **Version:** `1.0.0`

> **Disclosure & Non-Affiliation:** Independent personal research by Jordan D. Endres. All Lean 4.37.0 proofs, negative controls, exact rational oracle parity checks, 4-class red-team tests, and 5-kernel Palomar replays are independently machine-checked. Zero affiliation with, endorsement by, or sponsorship from Xavier D'Haultfœuille, Yagan Hazard, Philipp Ketz, CREST, PSE, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Mathematical Formulation (`arXiv:2611.21496`, Eqs. 3–15)

Following Imbens and Angrist (1994), consider a binary instrument $`Z \in \{0, 1\}`$, a binary treatment $`D = D(Z) \in \{0, 1\}`$, and potential outcomes $`Y(d, z)`$ under **Assumption 1**: (i) exclusion $`Y(d, 1) = Y(d, 0) = Y(d)`$ a.s., (ii) independence $`(Y(1), Y(0), D(1), D(0)) \perp Z`$, (iii) monotonicity $`D(1) \ge D(0)`$ a.s. (no defiers), and (iv) nontrivial instrument $`\mathrm{Var}(Z) > 0`$. Whenever compliers have positive share $`P(D(1) > D(0)) > 0`$, the Local Average Treatment Effect (LATE) $`\theta = E[Y(1) - Y(0) \mid D(1) > D(0)]`$ is identified by the Wald estimand $`\theta = \mu_{\mathrm{RF}} / \mu_{\mathrm{FS}}`$.

As highlighted by Balke and Pearl (1997) and sharply characterized by Kitagawa (2015, Theorem 1), Assumption 1 implies testable moment inequalities beyond $`0 \le \mu_{\mathrm{FS}} \le 1`$: for every Borel set $`A`$,

$$
P(D = 1, Y \in A \mid Z = 1) \ge P(D = 1, Y \in A \mid Z = 0), \qquad
P(D = 0, Y \in A \mid Z = 0) \ge P(D = 0, Y \in A \mid Z = 1).
$$

D'Haultfœuille, Hazard, and Ketz (2026, `arXiv:2611.21496v1`) exploit these polyhedral restrictions directly for frequentist inference on $`\theta`$ via a Moreira (2003)-style Conditional Likelihood Ratio (CLR) test that generalizes Anderson and Rubin (1949) while maintaining uniform asymptotic size control under arbitrary instrument strength (including $`\mu_{\mathrm{FS}} = 0`$):

1. **Binary Outcome Polyhedron (Sec. 2.2.1):** Decomposing $`\mu_{\mathrm{RF}} = \mu_{\mathrm{RF}}^1 - \mu_{\mathrm{RF}}^0`$ with $`\mu = (\mu_{\mathrm{RF}}^1, \mu_{\mathrm{RF}}^0, \mu_{\mathrm{FS}})^\top`$, the feasible polyhedron and null slice at $`H_0 : \theta = \theta_0`$ are

```math
\mathcal{M} = \{m \in \mathbb{Q}^3 : 0 \le m_{\mathrm{RF}}^1 \le m_{\mathrm{FS}} \le 1,\; 0 \le m_{\mathrm{RF}}^0 \le m_{\mathrm{FS}} \le 1\}, \qquad
\mathcal{M}(\theta_0) = \{m \in \mathcal{M} : R(\theta_0)^\top m = 0\},
```

with $`R(\theta_0) = (1, -1, -\theta_0)^\top`$. The same polyhedral geometry extends to $`K`$-valued discrete outcomes ($`L = 2K - 1`$, Eq. 12) and $`K`$-bin partitioned continuous outcomes ($`L = 4K - 1`$, Eqs. 13–15).

2. **Constrained Likelihood Ratio & Schur Sufficient Statistic (Eqs. 10–11, Lemma 1):** For asymptotic covariance $`\Sigma`$,

$$
\mathrm{LR}(\theta_0) = \min_{m \in \mathcal{M}(\theta_0)} (\hat{\mu} - m)^\top \Sigma^{-1} (\hat{\mu} - m) - \min_{m \in \mathcal{M}} (\hat{\mu} - m)^\top \Sigma^{-1} (\hat{\mu} - m).
$$

Conditioning on the Schur-orthogonalized statistic $`U(\theta_0) = (\hat{\mu}_{\mathrm{RF}}^0 - \lambda_2 \hat{r}_1(\theta_0), \hat{\mu}_{\mathrm{FS}} - \lambda_3 \hat{r}_1(\theta_0))^\top`$ with $`\hat{r}_1(\theta_0) = R(\theta_0)^\top \hat{\mu}`$ and $`\lambda_k = \Sigma_{\theta_0, k} / \Sigma_{\theta_0, 1}`$ eliminates nuisance dependence because $`\mathrm{Cov}(\hat{r}_1(\theta_0), U(\theta_0)) = 0`$ and $`C(\theta_0) B(\theta_0) A(\theta_0) = I_3`$.

3. **Zero-MC At-Most-4-QP Implementation (Sec. 2.4, Proposition 3):** Because $`z \mapsto \mathrm{CLR}_n(\theta_0, z)`$ is convex, exact $`\alpha`$-level inference for $`0 < \alpha < 1/2`$ requires **zero Monte Carlo simulation** and **at most four convex QPs**: two QPs evaluate $`\mathrm{LR}_n(\theta_0)`$ and the projected constrained estimator $`\tilde{\theta} = R(0)^\top \tilde{\mu} / \tilde{\mu}_{\mathrm{FS}}`$, and at most two additional QPs evaluate $`\mathrm{CLR}_n(\theta_0, q)`$ at the analytic tail quantile $`q`$.

---

## 2. Five-Pillar Pure-`Init` Lean 4.37.0 Verification Architecture

All proofs compile in **Pure-`Init` Lean `4.37.0`** (`leanprover/lean4:v4.37.0`, `lake_dir = "lean"`, `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]`, `0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) atop verbatim vendored `ConstellationCore v1.5.0` (`lean/Vendor/ConstellationCoreSingle.lean`, SHA-256 `81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`, `4` pillars consumed: `RatQ`, `LinAlg`, `CertComb`, `WireJson`; `28` canon references, `0` duplicate candidates via `rc trust-audit reuse-audit`).

### 2.1 Five-Pillar Theorem Map

| Pillar | Lean Proof Module | Core Formalized Results (`arXiv:2611.21496`) | Headline Theorems |
| :---: | :--- | :--- | :--- |
| **P1** | `LateCert.Proofs.KitagawaPolyhedron` | Binary Kitagawa polyhedron $`\mathcal{M} \implies \theta \in [-1, 1]`$ (`LT01`), extreme sharpness at $`\pm 1`$, finite $`K=3`$ (`LT03`) & general $`K`$ simplex via `LinAlg.sumFinRatQ`, continuous $`K=2`$ partition enclosure (`LT04`), $`n p \ge 30`$ cell gate, defier `W2` & global QP optimality `1/50`. | `thm1_binary_kitagawa_late_bounds`, `sec222_k3_simplex_late_bounds`, `sec222_general_k_simplex_late_bounds`, `eq13_14_continuous_partition_rf_enclosure`, `witness_W2_defier_violation`, `witness_W2_global_min_sq_dist` |
| **P2** | `LateCert.Proofs.WeakIvLinearNull` | Wald-vs-linear null equivalence for $`\mu_{\mathrm{FS}} > 0`$ (`LT02`), total origin membership $`(0,0,0) \in \mathcal{M}(\theta_0)`$ for all $`\theta_0`$, out-of-range collapse $`\lvert\theta_0\rvert > 1 \implies \mathcal{M}(\theta_0) = \{(0,0,0)\}`$, Eqs. 12 & 15, weak-IV witness (`W1`). | `eq7_weak_iv_linear_null_equiv`, `eq7_zero_origin_universal_in_null`, `eq7_out_of_range_gt_one_collapses_null`, `eq7_out_of_range_lt_neg_one_collapses_null`, `witness_W1_weak_iv_zero_first_stage` |
| **P3** | `LateCert.Proofs.SchurSufficientStat` | Exact rational & explicit bilinear-form Schur orthogonality $`R^\top \Sigma (e_k - \lambda_k R) = 0`$ (`LT05`), left & right inverse $`C B A = B A C = I_3`$ (`LT06`), direct `LinAlg.matMul` integer inverse, AR non-negativity & null vanishing. | `lemma1_schur_orthogonality`, `lemma1_schur_bilinear_orthogonality`, `lemma1_matrix_inverse_C_BA`, `lemma1_matrix_inverse_BA_C`, `lemma1_integer_CBA_matMul_id`, `lemma1_ar_stat_nonneg` |
| **P4** | `LateCert.Proofs.ConstrainedLrAndCi` | Non-negativity $`\mathrm{LR}(\theta_0) \ge 0`$ from subset nesting (`LT07`), end-to-end polyhedral CI containment $`\tilde{\theta} \in \mathrm{CI}_{1-\alpha}`$ (`LT08`), $`\tilde{\mu}_{\mathrm{FS}} = 0 \implies \mathrm{CS} = \Theta`$, constrained null dominance $`Q_{\mathrm{null}} \ge \mathrm{AR}`$ (`LT09`; $`\mathrm{LR} \ge \mathrm{AR}`$ whenever $`\hat{\mu} \in \mathcal{M}`$), $`\eta`$-floor non-rejection, `4.5x` lift (`W3`). | `eq10_lr_nonneg_from_nesting`, `sec24_constrained_estimator_in_null`, `sec24_constrained_estimator_min_in_ci`, `sec224_constrained_null_dominates_ar`, `witness_W3_boundary_lr_dominates_ar` |
| **P5** | `LateCert.Proofs.Channel1Bridge` | Connectome Decision Spine v10 Pillar 10B binary IV/LATE cohort admissibility, bounded LATE $`\theta \in [-1, 1]`$ (`LT10`), small-cell gate & batch cohort certification via `CertComb.checkAll`. | `channel1_iv_late_polyhedral_sound`, `channel1_gate_sound`, `channel1_all_cohorts_sound` |
| **Cap** | `LateCert.Proofs.Compositional` | Joint 5-pillar universally quantified capstone, combined `W1`–`W3` witness bundle, and `WireJson` LF-safety theorem. | `latecert_five_pillar_crown`, `latecert_three_witnesses_hold`, `latecert_wire_json_lf_hygiene` |

### 2.2 Exhaustive Per-Module Axiom Audit (`lean/VerifyAxioms.lean`)

Every one of the **108 project-owned public theorems** is pinned via `#guard_msgs (whitespace := lax) in #print axioms` in `lean/VerifyAxioms.lean`, alongside **54 headline domain pins** and **27 anonymous examples** in `lean/Challenge.lean`:

| Lean Module | Public Theorems | Zero-Axiom `[]` | `[propext]` Only | Disallowed Axioms |
| :--- | :---: | :---: | :---: | :---: |
| `LateCert.RatQAlgebra` | 50 | 2 | 48 | 0 |
| `LateCert.Proofs.KitagawaPolyhedron` | 20 | 7 | 13 | 0 |
| `LateCert.Proofs.WeakIvLinearNull` | 10 | 3 | 7 | 0 |
| `LateCert.Proofs.SchurSufficientStat` | 8 | 0 | 8 | 0 |
| `LateCert.Proofs.ConstrainedLrAndCi` | 12 | 3 | 9 | 0 |
| `LateCert.Proofs.Channel1Bridge` | 5 | 4 | 1 | 0 |
| `LateCert.Proofs.Compositional` | 3 | 1 | 2 | 0 |
| **Project-Owned Total** | **108** | **20** | **88** | **0** |
| Vendored `ConstellationCoreSingle.lean` (`v1.5.0`) | 254 | — | — | 0 (`Classical.choice`, `sorryAx`) |
| **Combined Public Theorems** | **362** | — | — | **0** |

All **8 lowercase negative controls** (`lean/neg/neg_01_defier_in_kitagawa.lean` through `lean/neg/neg_08_channel1_small_cell_admitted.lean`) directly invoke the Tier-1/Tier-2 evaluators and fail strictly via genuine Lean kernel refutation (`Tactic decide proved that the proposition ... is false`, `rc = 1`).

---

## 3. Zero-MC 4-QP Python CLR Engine, 144 Golden Vectors & Red-Team Verification

`python/late_clr.py` (stdlib-only, `0 B` GPU) implements:

1. **Exact `fractions.Fraction` Oracle:** Bit-exact mirror of all Lean Tier-2 evaluators, exact rational Schur matrices $`A(\theta_0), B(\theta_0), C(\theta_0)`$, and exact active-set face-enumeration convex QP solvers (`solve_binary_qp_exact`) over the 5-facet binary Kitagawa polytope $`\mathcal{M}`$ and null slice $`\mathcal{M}(\theta_0)`$.
2. **144/144 Golden Vector Parity:** `lean/EmitGoldenVectors.lean` emits `144` exact rational test vectors (`artifacts/golden_vectors.json`, SHA-256 `fa79a9a37db6448aa6633ed8e17e1bf9763938332a1a8c74ade29817033357f6`) spanning binary Kitagawa (`32`), $`K=3`$ simplex (`20`), continuous $`K=2`$ partition + small-cell (`20`), weak-IV linear null (`24`), Schur $`A/B/C/\mathrm{AR}`$ (`24`), constrained LR/CI (`12`), and Channel-1 cohorts (`12`). `tests/test_latecert.py` and `scripts/verify_all.py` verify all **144/144 vectors** (**744 exact `Fraction` scalar comparisons**) with `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0` (`PASS_EXACT_PARITY`).
3. **Zero-MC At-Most-4-QP CLR Test & Appendix A Table 2 Confidence Set Inversion:** `clr_test_binary` executes Proposition 3 of `arXiv:2611.21496v1` in strictly `2` or `4` QP solves (`qp_solves <= 4`, `simulation_draws == 0`), using machine-precision `norm_cdf` / `norm_ppf` inversion; `clr_confidence_set_binary` implements Appendix A Table 2's closed-form $`\mathcal{G} = \Theta \setminus (J_+ \cup J_-)`$ characterization with dyadic search and bisection over $`\Theta = [-1, 1]`$ (catching arbitrarily narrow rejection gaps), guaranteeing $`\tilde{\theta} \in \mathrm{CI}_{1-\alpha}`$ and returning the exact unconstrained AR acceptance set alongside.
4. **4-Class Red-Team Suite (`tests/test_red_team.py`, 4/4 PASS):**
   - **RT1 (Weak-IV $`\mu_{\mathrm{FS}} \to 0`$):** Confirms `eval_wald_ratio` raises at `0/0` and explodes to `200.0` at $`\mu_{\mathrm{FS}} = 10^{-4}`$, while `clr_test_binary` remains finite (`qp_solves <= 4`, `simulation_draws == 0`) and yields $`\mathrm{CS} = [-1, 1]`$ at $`\tilde{\mu} = 0`$.
   - **RT2 (Defier `W2`):** Detects $`\hat{\mu} = (2/5, 1/10, 1/5) \notin \mathcal{M}`$ with exact global minimum projection $`(3/10, 1/10, 3/10)`$ and $`Q_{\mathrm{full}} = 1/50 > 0`$.
   - **RT3 (Boundary Power Gain `W3`):** Reproduces exact $`\mathrm{LR}(2) = 9/75 = 3/25 > 2/75 = \mathrm{AR}(2)`$ (`4.5x` exact lift) and confirms at $`\Sigma = \frac{1}{120} I_3`$ that unconstrained $`\mathrm{AR}`$ fails to reject (`3.2000 < 3.8415`, `ar_reject = False`) while constrained CLR strictly rejects (`LR = 14.4000`, `reject = True`).
   - **RT4 (Small-Cell $`n p < 30`$ Diagnostic):** Flags sparse 4-bin continuous partitions (`n = 80`, `min_cell_count < 30`) with `SMALL_CELL_NORMAL_APPROX_UNRELIABLE` while certifying balanced `n = 320` (`min_cell_count = 40 >= 30`) partitions.

---

## 4. Read-Only Channel-1 Connectome v10 Pillar 10B Audit

`scripts/channel1_connectome_late_audit.py` audits `connectome/ev_calibration.sqlite` strictly read-only (`?mode=ro`, `0` writes, `0 B` GPU) across `74` resolved telemetry rows spanning `4` domains (`harness2_plan` `n=39`, `radar` `n=20`, `frontier_discovery` `n=8`, `reflex_ab` `n=7`), writing redacted `artifacts/channel1_late_audit.json` (zero workstation paths):

- **Pooled Cohort (`n = 74`, `z_threshold = 0.65`, `d_threshold = 2.0`):** Exact empirical plug-in vector $`\hat{\mu} = (4/23, -34/161, -13/322)`$ violates Kitagawa monotonicity (`in_kitagawa_polyhedron_M = false`, unconstrained Wald undefined for $`\hat{\mu}_{\mathrm{FS}} < 0`$), with exact Euclidean projection $`(43/644, 0, 43/644)`$ (`q_dist_sq = 14009/207368`), covariance-weighted `q_full = 13.0996`, constrained $`\tilde{\theta} = 1.0`$, zero-MC 4-QP 95% CLR interval `[0.791016, 1.0]` (vs empty unconstrained AR set `[]`), and explicit `min_cell_count = 0 < 30` small-cell warning.
- **Per-Domain Strata:** `domain_frontier_discovery` (`n = 8`) satisfies Kitagawa polyhedron membership (`mu_hat = (1/4, 1/4, 1)`, `q_dist_sq = 0`, `LATE = 0`) but is explicitly flagged `POLYHEDRAL_VALID_SMALL_CELL_WARNING_SINGULAR_SIGMA`; `domain_radar` (`n = 20`) hits `KITAGAWA_BOUNDARY_PROJECTION_ACTIVE_SINGULAR_SIGMA` (`q_dist_sq = 9/25`); `domain_harness2_plan` and `domain_reflex_ab` exhibit zero-variance encouragement splits (`DEGENERATE_INSTRUMENT_ZERO_VAR`). This demonstrates on real telemetry why Kitagawa validation and the Sec. 2.2.3 small-cell guard prevent spurious unconstrained Wald claims.

---

## 5. Anti-Goodhart Dual-TCB & Palomar Multi-Kernel Replay

Full trust-boundary accounting is detailed in [`TRUSTED_BASE.md`](TRUSTED_BASE.md):

- **Tier-1 Human-Audit Surface (`lean/LateCert/Spec/SecuritySpec.lean`):** **40 LOC** (`0.8024% <= 5.00%` of **4,985** project-owned LOC across `25` project files; transitive Tier-1 import closure is self-contained over vendored `ConstellationCoreSingle.lean`).
- **4-Strata Disjoint Project Sum:** `40 (Tier-1) + 171 (Tier-2) + 2,262 (Disjoint Proofs) + 2,512 (Safe Host Python) = 4,985 LOC` (`100.00%`).
- **Stratum 5 (Excluded Vendored Canon):** `4,109` stripped LOC (`5,019` raw lines, `225,993` B) -> Full repo total **9,094 LOC** (`0.4399%`). Verified against `rc trust-audit boundary` (`0`-LOC Lean delta at `6,582` Lean LOC; `beta_audit = 0.0%`; `PASS_BOUNDARY_WITHIN_BUDGET`) and `6/6` hard-negative scanner self-tests (`anti_goodhart_vendor_excluded: true`).
- **Palomar 5-Kernel Replay:** All `54` theorems in `lean/Challenge.lean` (`comparator.json` and `comparator/latecert.json`, `comparator_hash = ee1229bf3e211bb20291ab97dfce461f6b1b4e6b862110adc478c666518bb501`) replay cleanly across `5/5` independent Lean 4 kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) at `KERNEL_PARANOID`.

---

## References

1. Xavier D'Haultfœuille, Yagan Hazard, and Philipp Ketz (2026). *Never too LATE: Exploiting restrictions for inference on the Local Average Treatment Effect*. arXiv preprint `arXiv:2611.21496v1` (`2026-11-16`, `econ.EM`). https://arxiv.org/abs/2611.21496v1
2. Guido W. Imbens and Joshua D. Angrist (1994). *Identification and Estimation of Local Average Treatment Effects*. Econometrica, 62(2), 467–475.
3. Toru Kitagawa (2015). *A Test for Instrument Validity*. Econometrica, 83(5), 2043–2063.
4. Alexander Balke and Judea Pearl (1997). *Bounds on Treatment Effects from Studies with Imperfect Compliance*. Journal of the American Statistical Association, 92(439), 1171–1176.
5. Marcelo J. Moreira (2003). *A Conditional Likelihood Ratio Test for Structural Models*. Econometrica, 71(4), 1027–1048.
6. Theodore W. Anderson and Herman Rubin (1949). *Estimation of the Parameters of a Single Equation in a Complete System of Stochastic Equations*. Annals of Mathematical Statistics, 20(1), 46–63.
7. Jordan D. Endres (2026). *ConstellationCore v1.5.0: Shared Pure-Init Lean 4 Verification Canon*. Zenodo. https://doi.org/10.5281/zenodo.25631974
