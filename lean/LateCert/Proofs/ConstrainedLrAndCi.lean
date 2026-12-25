/-
  LateCert.Proofs.ConstrainedLrAndCi — Pillar 4 Formal Proofs (Eq. 10, Sec. 2.4-2.5, LT07-LT09/W3)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import LateCert.Spec.ConstrainedLrAndCi
import LateCert.Proofs.WeakIvLinearNull
import LateCert.Proofs.SchurSufficientStat

namespace LateCert.Proofs.ConstrainedLrAndCi

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open LateCert.Spec
open LateCert.RatQAlgebra
open LateCert.Proofs.KitagawaPolyhedron
open LateCert.Proofs.WeakIvLinearNull

theorem checkInCi_sound (lr cv : RatQ) :
    checkInCi lr cv = true ↔ RatQ.le lr cv :=
  lcDecideTrueIff

theorem checkClrReject_sound (lr cv eta : RatQ) :
    checkClrReject lr cv eta = true ↔ RatQ.lt cv lr ∧ RatQ.lt eta lr := by
  unfold checkClrReject RatQ.bltRat
  constructor
  · intro h
    exact ⟨lcDecideTrueIff.mp (CertComb.bool_and_left h),
           lcDecideTrueIff.mp (CertComb.bool_and_right h)⟩
  · intro ⟨h1, h2⟩
    rw [lcDecideTrueIff.mpr h1, lcDecideTrueIff.mpr h2]
    rfl

/-- `LT07` (Eq. 10): Constrained Likelihood Ratio non-negativity from polyhedral nesting `M(theta0) subseteq M`. -/
theorem eq10_lr_nonneg_from_nesting (qNull qFull : RatQ) :
    LrNonnegSpec qNull qFull := by
  intro _ hle
  exact (lcRatQ_sub_nonneg_iff qFull qNull).mpr hle

/-- Abstract polyhedral nesting: if `qFull <= Q(m)` for all `m in M` and `m* in M(theta0)`, then `0 <= LR`. -/
theorem eq10_lr_nonneg_from_subset_min
    (Q : RatQ → RatQ → RatQ → RatQ) (qFull m1 m0 mfs theta0 : RatQ)
    (hFullMin : ∀ a b c, InBinaryKitagawa a b c → RatQ.le qFull (Q a b c))
    (hNullMem : InBinaryKitagawaNull m1 m0 mfs theta0) :
    RatQ.le RatQ.zero (evalLrStat (Q m1 m0 mfs) qFull) := by
  have hle : RatQ.le qFull (Q m1 m0 mfs) := hFullMin m1 m0 mfs (eq7_null_subset_polyhedron hNullMem)
  exact (lcRatQ_sub_nonneg_iff qFull (Q m1 m0 mfs)).mpr hle

/-- `LT08a` (Sec. 2.4-2.5): Projected constrained estimator `theta_tilde = (t1-t0)/tfs` satisfies `m_tilde in M(theta_tilde)` and `theta_tilde in [-1, 1]`. -/
theorem sec24_constrained_estimator_in_null {t1 t0 tfs : RatQ}
    (hM : InBinaryKitagawa t1 t0 tfs) (hpos : RatQ.lt RatQ.zero tfs) :
    InBinaryKitagawaNull t1 t0 tfs (evalConstrainedTheta t1 t0 tfs hpos) ∧
    LateInInterval (evalConstrainedTheta t1 t0 tfs hpos) (RatQ.neg RatQ.one) RatQ.one := by
  have hlin : LinearNullHolds t1 t0 tfs (evalConstrainedTheta t1 t0 tfs hpos) :=
    (eq7_weak_iv_linear_null_equiv hpos).mp (RatQ.eqv_refl _)
  have hEq : RatQ.eqv (RatQ.sub t1 t0) (RatQ.mul (evalConstrainedTheta t1 t0 tfs hpos) tfs) :=
    (lcRatQ_eqv_sub_zero_iff _ _).mp hlin
  exact ⟨⟨hM, hlin⟩, thm1_binary_kitagawa_late_bounds hM hpos hEq⟩

/-- `LT08b` (Sec. 2.4-2.5): Since `LR(theta_tilde) = 0 <= cv`, constrained estimator is always inside `CI_{1-alpha}`. -/
theorem sec24_constrained_estimator_in_clr_ci (lrAtHat cv : RatQ) :
    CiContainsEstimatorSpec lrAtHat cv := by
  intro hZero hCv
  exact lcRatQ_le_of_eqv_left (RatQ.eqv_symm hZero) hCv

/-- Executable CI containment follows whenever `LR = 0` and `0 <= cv`. -/
theorem sec24_constrained_estimator_checkInCi_true {lrAtHat cv : RatQ}
    (hZero : RatQ.eqv lrAtHat RatQ.zero) (hCv : RatQ.le RatQ.zero cv) :
    checkInCi lrAtHat cv = true :=
  (checkInCi_sound lrAtHat cv).mpr (sec24_constrained_estimator_in_clr_ci lrAtHat cv hZero hCv)

/-- End-to-end polyhedral CI containment (`M4` chain): for any minimizer `(t1, t0, tfs) in M` with
    `tfs > 0`, since `(t1, t0, tfs) in M(theta_tilde)`, any null minimum `qNull <= Q(m)` over
    `M(theta_tilde)` satisfies `LR(theta_tilde) = qNull - Q(t1,t0,tfs) <= 0 <= cv` and `checkInCi = true`. -/
theorem sec24_constrained_estimator_min_in_ci
    (Q : RatQ → RatQ → RatQ → RatQ) {t1 t0 tfs qNull cv : RatQ}
    (hM : InBinaryKitagawa t1 t0 tfs) (hpos : RatQ.lt RatQ.zero tfs)
    (hNullMin : ∀ a b c, InBinaryKitagawaNull a b c (evalConstrainedTheta t1 t0 tfs hpos) →
      RatQ.le qNull (Q a b c))
    (hCv : RatQ.le RatQ.zero cv) :
    RatQ.le (evalLrStat qNull (Q t1 t0 tfs)) cv ∧
    checkInCi (evalLrStat qNull (Q t1 t0 tfs)) cv = true := by
  have ⟨hEstNull, _⟩ := sec24_constrained_estimator_in_null hM hpos
  have hqle : RatQ.le qNull (Q t1 t0 tfs) := hNullMin t1 t0 tfs hEstNull
  have hlr_le0 : RatQ.le (evalLrStat qNull (Q t1 t0 tfs)) RatQ.zero := by
    have h1 := lcRatQ_sub_le_sub hqle (RatQ.le_refl (Q t1 t0 tfs))
    exact lcRatQ_le_of_eqv_right (lcRatQ_sub_self (Q t1 t0 tfs)) h1
  have hle : RatQ.le (evalLrStat qNull (Q t1 t0 tfs)) cv := RatQ.le_trans hlr_le0 hCv
  exact ⟨hle, (checkInCi_sound _ _).mpr hle⟩

/-- Sec. 2.5 footnote: when `m_tilde = (0, 0, 0)` minimizes `Q` over `M`, `LR(theta0) = 0 <= cv` for ALL `theta0` (`CS = Theta`). -/
theorem sec25_zero_first_stage_full_ci
    (Q : RatQ → RatQ → RatQ → RatQ) (qNull cv theta0 : RatQ)
    (hNullMin : ∀ a b c, InBinaryKitagawaNull a b c theta0 → RatQ.le qNull (Q a b c))
    (hCv : RatQ.le RatQ.zero cv) :
    RatQ.le (evalLrStat qNull (Q RatQ.zero RatQ.zero RatQ.zero)) cv := by
  have h0in : InBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero theta0 :=
    eq7_zero_origin_universal_in_null theta0
  have hqle : RatQ.le qNull (Q RatQ.zero RatQ.zero RatQ.zero) := hNullMin _ _ _ h0in
  have hlr_le0 : RatQ.le (evalLrStat qNull (Q RatQ.zero RatQ.zero RatQ.zero)) RatQ.zero := by
    have h1 := lcRatQ_sub_le_sub hqle (RatQ.le_refl (Q RatQ.zero RatQ.zero RatQ.zero))
    exact lcRatQ_le_of_eqv_right (lcRatQ_sub_self (Q RatQ.zero RatQ.zero RatQ.zero)) h1
  exact RatQ.le_trans hlr_le0 hCv

/-- `LT09` (Sec. 2.2.4): Constrained null QP dominates unconstrained AR null QP (`M(theta0) subseteq {R'm=0}`). -/
theorem sec224_constrained_null_dominates_ar
    (Q : RatQ → RatQ → RatQ → RatQ) (qUnconstNull m1 m0 mfs theta0 : RatQ)
    (hUncMin : ∀ a b c, LinearNullHolds a b c theta0 → RatQ.le qUnconstNull (Q a b c))
    (hConMem : InBinaryKitagawaNull m1 m0 mfs theta0) :
    RatQ.le qUnconstNull (Q m1 m0 mfs) :=
  hUncMin m1 m0 mfs hConMem.2

/-- Step 1 of Sec. 2.4 algorithm: `LR <= eta` guarantees non-rejection. -/
theorem sec24_eta_floor_nonrejection {lr cv eta : RatQ} (hle : RatQ.le lr eta) :
    checkClrReject lr cv eta = false := by
  apply CertComb.bool_eq_false_of_not_true
  intro hrej
  have ⟨_, hgt⟩ := (checkClrReject_sound lr cv eta).mp hrej
  exact lcRatQ_lt_le_false hgt hle

/-! ### Sharpness Witness `W3`: `4.5x` Boundary Constrained LR Lift Over Unconstrained AR -/

/-- Identity `3 x 3` covariance matrix `I_3`. -/
def lcIdSymMat3 : SymMat3 :=
  ⟨RatQ.one, RatQ.zero, RatQ.zero, RatQ.one, RatQ.zero, RatQ.one⟩

/-- `W3`: At `mu_hat = (1/5, 1/5, 1/5) in M`, `Sigma = I_3`, `theta0 = 2`, `M(2) = {(0,0,0)}`,
    `AR(2) = 2/75`, `LR(2) = 9/75 = (9/2) * AR(2)` (`4.5x` lift). -/
theorem witness_W3_boundary_lr_dominates_ar :
    let m := lcMkRatQ 1 5
    let th0 := RatQ.ofInt 2
    let hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 lcIdSymMat3 th0) := by decide
    InBinaryKitagawa m m m ∧
    (∀ a b c, InBinaryKitagawaNull a b c th0 →
      RatQ.eqv a RatQ.zero ∧ RatQ.eqv b RatQ.zero ∧ RatQ.eqv c RatQ.zero) ∧
    RatQ.eqv (evalEuclidDistSq3 m m m RatQ.zero RatQ.zero RatQ.zero) (lcMkRatQ 9 75) ∧
    RatQ.eqv (evalArStat3 lcIdSymMat3 m m m th0 hpos) (lcMkRatQ 2 75) ∧
    RatQ.lt (evalArStat3 lcIdSymMat3 m m m th0 hpos)
            (evalEuclidDistSq3 m m m RatQ.zero RatQ.zero RatQ.zero) ∧
    RatQ.eqv (evalEuclidDistSq3 m m m RatQ.zero RatQ.zero RatQ.zero)
             (RatQ.mul (lcMkRatQ 9 2) (evalArStat3 lcIdSymMat3 m m m th0 hpos)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_, rfl, rfl, by decide, rfl⟩
  intro a b c hN
  exact eq7_out_of_range_gt_one_collapses_null (by decide : RatQ.lt RatQ.one (RatQ.ofInt 2)) hN

end LateCert.Proofs.ConstrainedLrAndCi
