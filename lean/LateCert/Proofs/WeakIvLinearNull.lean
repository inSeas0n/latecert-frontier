/-
  LateCert.Proofs.WeakIvLinearNull — Pillar 2 Formal Proofs (Eqs. 3, 7, 12, 15, LT02/W1)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import LateCert.Spec.WeakIvLinearNull
import LateCert.Proofs.KitagawaPolyhedron

namespace LateCert.Proofs.WeakIvLinearNull

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open LateCert.Spec
open LateCert.RatQAlgebra
open LateCert.Proofs.KitagawaPolyhedron

theorem checkLinearNull_sound (m1 m0 mfs theta0 : RatQ) :
    checkLinearNull m1 m0 mfs theta0 = true ↔ LinearNullHolds m1 m0 mfs theta0 :=
  lcDecideTrueIff

theorem checkBinaryKitagawaNull_sound (m1 m0 mfs theta0 : RatQ) :
    checkBinaryKitagawaNull m1 m0 mfs theta0 = true ↔
    InBinaryKitagawaNull m1 m0 mfs theta0 := by
  unfold checkBinaryKitagawaNull InBinaryKitagawaNull
  constructor
  · intro h
    exact ⟨(checkBinaryKitagawa_sound m1 m0 mfs).mp (CertComb.bool_and_left h),
           (checkLinearNull_sound m1 m0 mfs theta0).mp (CertComb.bool_and_right h)⟩
  · intro ⟨hM, hN⟩
    rw [(checkBinaryKitagawa_sound m1 m0 mfs).mpr hM,
        (checkLinearNull_sound m1 m0 mfs theta0).mpr hN]
    rfl

/-- `LT02a` (Eq. 7): For `mfs > 0`, Wald ratio null `(m1-m0)/mfs = theta0` iff linear null `R(theta0)'m = 0`. -/
theorem eq7_weak_iv_linear_null_equiv {m1 m0 mfs theta0 : RatQ}
    (hpos : RatQ.lt RatQ.zero mfs) :
    RatQ.eqv (evalWaldRatio m1 m0 mfs hpos) theta0 ↔ LinearNullHolds m1 m0 mfs theta0 := by
  unfold evalWaldRatio LinearNullHolds
  rw [lcRatQ_divPos_eqv_iff (RatQ.sub m1 m0) mfs theta0 hpos]
  exact (lcRatQ_eqv_sub_zero_iff (RatQ.sub m1 m0) (RatQ.mul theta0 mfs)).symm

/-- `LT02b` (Eq. 7 totality): At `mfs = 0`, origin `(0, 0, 0)` belongs to `M(theta0)` for EVERY `theta0`. -/
theorem eq7_zero_origin_universal_in_null (theta0 : RatQ) :
    InBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero theta0 := by
  refine ⟨⟨RatQ.le_refl RatQ.zero, RatQ.le_refl RatQ.zero,
           RatQ.le_refl RatQ.zero, RatQ.le_refl RatQ.zero, by decide⟩, ?_⟩
  unfold LinearNullHolds
  have h1 : RatQ.eqv (RatQ.sub RatQ.zero RatQ.zero) RatQ.zero := lcRatQ_sub_self RatQ.zero
  have h2 : RatQ.eqv (RatQ.mul theta0 RatQ.zero) RatQ.zero := lcRatQ_mul_zero theta0
  exact RatQ.eqv_trans (lcRatQ_eqv_sub_congr h1 h2) (lcRatQ_sub_self RatQ.zero)

theorem eq7_null_subset_polyhedron {m1 m0 mfs theta0 : RatQ}
    (h : InBinaryKitagawaNull m1 m0 mfs theta0) :
    InBinaryKitagawa m1 m0 mfs :=
  h.1

/-- Collapse theorem (upper): if `theta0 > 1`, then `M(theta0) = {(0, 0, 0)}`. -/
theorem eq7_out_of_range_gt_one_collapses_null {m1 m0 mfs theta0 : RatQ}
    (hgt : RatQ.lt RatQ.one theta0)
    (hN : InBinaryKitagawaNull m1 m0 mfs theta0) :
    RatQ.eqv m1 RatQ.zero ∧ RatQ.eqv m0 RatQ.zero ∧ RatQ.eqv mfs RatQ.zero := by
  have hM := hN.1
  have hlin : RatQ.eqv (RatQ.sub m1 m0) (RatQ.mul theta0 mfs) :=
    (lcRatQ_eqv_sub_zero_iff _ _).mp hN.2
  have hrf_hi : RatQ.le (RatQ.sub m1 m0) mfs := (thm1_binary_kitagawa_rf_bounds hM).2
  have hmul_le : RatQ.le (RatQ.mul theta0 mfs) mfs := lcRatQ_le_of_eqv_left hlin hrf_hi
  have hmfs_nn : RatQ.le RatQ.zero mfs := thm1_binary_kitagawa_mfs_nonneg hM
  have hmfs_zero : RatQ.eqv mfs RatQ.zero := lcRatQ_zero_of_mul_gt_self hgt hmfs_nn hmul_le
  have hm1_zero : RatQ.eqv m1 RatQ.zero :=
    RatQ.le_antisymm_eqv (lcRatQ_le_of_eqv_right hmfs_zero hM.2.1) hM.1
  have hm0_zero : RatQ.eqv m0 RatQ.zero :=
    RatQ.le_antisymm_eqv (lcRatQ_le_of_eqv_right hmfs_zero hM.2.2.2.1) hM.2.2.1
  exact ⟨hm1_zero, hm0_zero, hmfs_zero⟩

/-- Collapse theorem (lower): if `theta0 < -1`, then `M(theta0) = {(0, 0, 0)}`. -/
theorem eq7_out_of_range_lt_neg_one_collapses_null {m1 m0 mfs theta0 : RatQ}
    (hlt : RatQ.lt theta0 (RatQ.neg RatQ.one))
    (hN : InBinaryKitagawaNull m1 m0 mfs theta0) :
    RatQ.eqv m1 RatQ.zero ∧ RatQ.eqv m0 RatQ.zero ∧ RatQ.eqv mfs RatQ.zero := by
  have hM := hN.1
  have hlin : RatQ.eqv (RatQ.sub m1 m0) (RatQ.mul theta0 mfs) :=
    (lcRatQ_eqv_sub_zero_iff _ _).mp hN.2
  have hrf_lo : RatQ.le (RatQ.neg mfs) (RatQ.sub m1 m0) := (thm1_binary_kitagawa_rf_bounds hM).1
  have hlo_mul : RatQ.le (RatQ.neg mfs) (RatQ.mul theta0 mfs) :=
    lcRatQ_le_of_eqv_right hlin hrf_lo
  have hneg_le : RatQ.le (RatQ.neg (RatQ.mul theta0 mfs)) (RatQ.neg (RatQ.neg mfs)) :=
    lcRatQ_neg_le_neg hlo_mul
  have hneg_mul_le : RatQ.le (RatQ.mul (RatQ.neg theta0) mfs) mfs :=
    lcRatQ_le_of_eqv_left (RatQ.eqv_symm (lcRatQ_neg_mul theta0 mfs))
      (lcRatQ_le_of_eqv_right (lcRatQ_neg_neg mfs) hneg_le)
  have hgt : RatQ.lt RatQ.one (RatQ.neg theta0) := by
    show (1 : Int) * (theta0.den : Int) < (-theta0.num) * ((1 : Nat) : Int)
    have h0 : theta0.num * ((1 : Nat) : Int) < (-1 : Int) * (theta0.den : Int) := hlt
    have hneg := lcInt_neg_lt_neg h0
    rw [Int.neg_mul, Int.neg_neg, ← Int.neg_mul] at hneg
    exact hneg
  have hmfs_nn : RatQ.le RatQ.zero mfs := thm1_binary_kitagawa_mfs_nonneg hM
  have hmfs_zero : RatQ.eqv mfs RatQ.zero := lcRatQ_zero_of_mul_gt_self hgt hmfs_nn hneg_mul_le
  have hm1_zero : RatQ.eqv m1 RatQ.zero :=
    RatQ.le_antisymm_eqv (lcRatQ_le_of_eqv_right hmfs_zero hM.2.1) hM.1
  have hm0_zero : RatQ.eqv m0 RatQ.zero :=
    RatQ.le_antisymm_eqv (lcRatQ_le_of_eqv_right hmfs_zero hM.2.2.2.1) hM.2.2.1
  exact ⟨hm1_zero, hm0_zero, hmfs_zero⟩

/-- Eq. 12: Finite `K = 3` Wald ratio equivalence to linear null residual. -/
theorem eq12_k3_linear_null_equiv {y1 y2 y3 p12 p13 p02 p03 mfs theta0 : RatQ}
    (hpos : RatQ.lt RatQ.zero mfs) :
    RatQ.eqv (RatQ.divPos (evalK3Rf y1 y2 y3 p12 p13 p02 p03) mfs hpos) theta0 ↔
    RatQ.eqv (evalK3LinearNullRes y1 y2 y3 p12 p13 p02 p03 mfs theta0) RatQ.zero := by
  unfold evalK3LinearNullRes
  rw [lcRatQ_divPos_eqv_iff (evalK3Rf y1 y2 y3 p12 p13 p02 p03) mfs theta0 hpos]
  exact (lcRatQ_eqv_sub_zero_iff _ _).symm

/-- Eq. 15: Continuous `K = 2` partition Wald ratio equivalence to linear null residual. -/
theorem eq15_partition_linear_null_equiv {rf1_1 rf1_2 rf0_1 rf0_2 mfs theta0 : RatQ}
    (hpos : RatQ.lt RatQ.zero mfs) :
    RatQ.eqv (RatQ.divPos (RatQ.sub (RatQ.add rf1_1 rf1_2) (RatQ.add rf0_1 rf0_2)) mfs hpos) theta0 ↔
    RatQ.eqv (evalPartitionK2LinearNullRes rf1_1 rf1_2 rf0_1 rf0_2 mfs theta0) RatQ.zero := by
  unfold evalPartitionK2LinearNullRes
  rw [lcRatQ_divPos_eqv_iff _ mfs theta0 hpos]
  exact (lcRatQ_eqv_sub_zero_iff _ _).symm

/-- `W1`: Weak-IV `mfs = 0` witness where `(0, 0, 0) in M(17/3)` without `0/0` Wald explosion. -/
theorem witness_W1_weak_iv_zero_first_stage :
    InBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero (lcMkRatQ 17 3) ∧
    checkBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero (lcMkRatQ 17 3) = true :=
  ⟨eq7_zero_origin_universal_in_null (lcMkRatQ 17 3), rfl⟩

end LateCert.Proofs.WeakIvLinearNull
