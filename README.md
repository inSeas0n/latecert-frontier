<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# LateCert: Pure-Init Lean 4.37.0 Polyhedral LATE Restrictions & Weak-IV-Safe Zero-MC CLR Inference (`arXiv:2611.21496`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="LateCert v1.0.0: Pure-Init Lean 4.37.0 Polyhedral LATE Restrictions and Zero-MC 4-QP CLR Inference for arXiv:2611.21496" src="assets/hero-light.svg" width="900">
  </picture>
</p>

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25638110.svg)](https://doi.org/10.5281/zenodo.25638110) [![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![Exact Parity](https://img.shields.io/badge/Golden%20Vectors-144%2F144%20(r%3D1.0)-7C3AED)](artifacts/golden_vectors.json)
[![Red-Team](https://img.shields.io/badge/Red--Team-RT1--RT4%20Pass-0D7A44)](tests/test_red_team.py)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.8024%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formalization and stdlib-only zero-Monte-Carlo Python CLR inference engine for **Xavier D'Haultfœuille, Yagan Hazard, and Philipp Ketz (`arXiv:2611.21496v1`, `2026-11-16`)**, *"Never too LATE: Exploiting restrictions for inference on the Local Average Treatment Effect"*.

Consumes verbatim vendored **[`ConstellationCore v1.5.0`](https://doi.org/10.5281/zenodo.25631974)** (Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872)) across `4` pillars (`RatQ`, `LinAlg`, `CertComb`, `WireJson`; `28` canon refs, `0` duplicates), proves **108 project-owned public theorems** (`20` zero-axiom `[]`, `88` `[propext]`) + `254` canon = **362 public theorems**, replays `54` Palomar pins across **5/5 independent Lean 4 kernels**, verifies **144/144** exact rational golden vectors (`744` scalar `Fraction` comparisons, `r = 1.0`, `0.0` drift), implements the **zero-MC at-most-4-QP CLR test** and **Appendix A Table 2 CI inversion** (`python/late_clr.py`), passes **RT1–RT4** red-team checks, and audits Connectome Decision Spine v10 Pillar 10B telemetry strictly read-only (`0 B` GPU).

---

## Five-Pillar Architecture (`arXiv:2611.21496v1`)

| Pillar | Lean Module (`lean/LateCert/`) | Formalized Results | Axioms (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **P1** | `Spec/KitagawaPolyhedron.lean` + `Proofs/` | Thm. 1 binary LATE polyhedron $`\theta \in [-1, 1]`$ (`LT01`), finite $`K=3`$ & general-$`K`$ simplex (`LT03`), continuous $`K=2`$ partition (`LT04`), `n*p >= 30` cell gate, defier `W2` & global QP min `1/50`. | `7 / 13` (20) |
| **P2** | `Spec/WeakIvLinearNull.lean` + `Proofs/` | Eqs. 3, 7, 12, 15 Wald-vs-linear null equivalence (`LT02`), total $`(0,0,0) \in \mathcal{M}(\theta_0)`$ (`W1`), out-of-range collapse $`\lvert\theta_0\rvert > 1 \implies \mathcal{M}(\theta_0) = \{0\}`$. | `3 / 7` (10) |
| **P3** | `Spec/SchurSufficientStat.lean` + `Proofs/` | Lemma 1 exact rational & bilinear Schur orthogonality $`\mathrm{Cov}(r_1, U) = 0`$ (`LT05`), exact $`C B A = B A C = I_3`$ (`LT06`), direct `LinAlg.matMul` inverse, AR non-negativity. | `0 / 8` (8) |
| **P4** | `Spec/ConstrainedLrAndCi.lean` + `Proofs/` | Eq. 10 $`\mathrm{LR} \ge 0`$ (`LT07`), end-to-end polyhedral $`\tilde{\theta} \in \mathrm{CI}_{1-\alpha}`$ (`LT08`), constrained null $`Q_{\mathrm{null}} \ge \mathrm{AR}`$ (`LT09`), `4.5x` LR lift (`W3`: `9/75` vs `2/75`). | `3 / 9` (12) |
| **P5** | `Spec/Channel1Bridge.lean` + `Proofs/` | Connectome v10 Pillar 10B binary IV/LATE polyhedral soundness (`LT10`), small-cell cohort gate, batch validator (`CertComb.checkAll`). | `4 / 1` (5) |
| **Cap** | `Proofs/Compositional.lean` + `RatQAlgebra.lean` | Joint 5-pillar capstone (`latecert_five_pillar_crown`), `W1`–`W3` bundle, `WireJson` LF hygiene (`3` + `50` algebra thms). | `3 / 50` (53) |

---

## Verified Metrics (`0 B` GPU)

- **Lean 4.37.0 (`lake_dir = "lean"`):** `18` positive modules (`17` owned + `1` verbatim vendored `ConstellationCoreSingle.lean` `v1.5.0`, `62/62` Lake jobs, `0` warnings, `0 sorry`, `0` Mathlib).
- **Palomar 5-Kernel Replay:** `27` anonymous examples + `54` `#guard_msgs` pins (`16 []`, `38 [propext]`) in `lean/Challenge.lean`, verified across `con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, and `nanoda_bin` (`KERNEL_PARANOID`).
- **Negative Controls:** `8/8` lowercase `lean/neg/neg_01..08.lean` genuine kernel refutations (`rc = 1`).
- **Exact Golden Parity:** `144/144` Lean-emitted vectors (`744` exact `Fraction` checks, `r = 1.0`, `0.0` drift, `PASS_EXACT_PARITY`).
- **Zero-MC 4-QP Python CLR Engine (`python/late_clr.py`):** Exact face-enumeration QP solver (`Fraction` & float64), Sec. 2.4 Proposition 3 test (`qp_solves <= 4`, `simulation_draws == 0`), Appendix A Table 2 closed-form $`\mathcal{G}`$ + dyadic/bisection CI inversion, and `4/4` red-team checks (`RT1` weak-IV, `RT2` defier `W2`, `RT3` `4.5x` AR lift `W3` with CLR reject vs AR accept, `RT4` small-cell `n*p < 30`).
- **Anti-Goodhart Dual-TCB:** Tier-1 `SecuritySpec.lean` = `40 / 4,985` project-owned LOC (**`0.8024% <= 5.00%`** ex-vendor; `9,094` full-repo LOC including `4,109` vendored canon; `0`-LOC Lean delta vs. `rc trust-audit boundary`; `6/6` scanner self-tests).

---

## Quickstart Verification

```bash
# Run from the repository root (latecert-frontier/)
export CUDA_VISIBLE_DEVICES=-1 ELAN_NO_UPDATE=1 PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1

# 1. Build Pure-Init Lean 4.37.0 proofs, axiom pins & golden vector emitter
(cd lean && lake build && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean Challenge.lean)

# 2. Run deterministic single-entry verifier (Lean + 8/8 neg + 144/144 parity + Dual-TCB + pins)
python -B scripts/verify_all.py --strict

# 3. Run Anti-Goodhart Dual-TCB self-tests, linter & full pytest + red-team suite
python -B scripts/trust_audit.py boundary --repo . --self-test --pretty
ruff check --no-cache python/ scripts/ tests/
pytest tests/ -v -p no:cacheprovider
```

---

## Attribution, Disclosure & License

Authored by **Jordan D. Endres** (`Independent Researcher`, Madison, WI; ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X); [`jordanendres.com`](https://jordanendres.com)) with AI assistance from Antigravity (`Gemini 4 Neon (XHigh)`). Independent personal research; not affiliated with, endorsed by, or sponsored by Xavier D'Haultfœuille, Yagan Hazard, Philipp Ketz, CREST, PSE, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

- **Code:** [MIT License](LICENSE)
- **Data & Verification Receipts:** [CC0-1.0](LICENSE-DATA-CC0)
- **Documentation & Technical Report:** [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0)
