/-
  LateCert.Proofs.KitagawaPolyhedron — Pillar 1 Formal Proofs (Thm. 1, Sec. 2.2.1-2.2.3, LT01/LT03/LT04/W2)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import LateCert.Spec.KitagawaPolyhedron
import LateCert.RatQAlgebra

namespace LateCert.Proofs.KitagawaPolyhedron

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open LateCert.Spec
open LateCert.RatQAlgebra

/-! ### Constructive Boolean-Prop Bridges (Zero `Classical.choice`) -/

theorem lcDecideTrueIff {P : Prop} [d : Decidable P] : decide P = true ↔ P := by
  cases d with
  | isTrue hp =>
    constructor
    · intro _; exact hp
    · intro _; rfl
  | isFalse hnp =>
    constructor
    · intro h; exact False.elim (Bool.noConfusion h)
    · intro hp; exact False.elim (hnp hp)

theorem lcCheckAll_mem {α : Type u} (p : α → Bool) :
    ∀ (xs : List α), CertComb.checkAll p xs = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, hmem => by cases hmem
  | y :: ys, hall, x, hmem => by
    have hy : p y = true := CertComb.bool_and_left hall
    have hys : CertComb.checkAll p ys = true := CertComb.bool_and_right hall
    cases hmem with
    | head => exact hy
    | tail _ htail => exact lcCheckAll_mem p ys hys x htail

/-! ### Section 2.2.1: Binary Kitagawa Polyhedron (`LT01`) -/

theorem checkBinaryKitagawa_sound (m1 m0 mfs : RatQ) :
    checkBinaryKitagawa m1 m0 mfs = true ↔ InBinaryKitagawa m1 m0 mfs := by
  unfold checkBinaryKitagawa InBinaryKitagawa RatQ.bleRat
  constructor
  · intro h
    have h1234 := CertComb.bool_and_left h
    have h5 := CertComb.bool_and_right h
    have h123 := CertComb.bool_and_left h1234
    have h4 := CertComb.bool_and_right h1234
    have h12 := CertComb.bool_and_left h123
    have h3 := CertComb.bool_and_right h123
    have h1 := CertComb.bool_and_left h12
    have h2 := CertComb.bool_and_right h12
    exact ⟨lcDecideTrueIff.mp h1, lcDecideTrueIff.mp h2, lcDecideTrueIff.mp h3,
      lcDecideTrueIff.mp h4, lcDecideTrueIff.mp h5⟩
  · intro ⟨h1, h2, h3, h4, h5⟩
    rw [lcDecideTrueIff.mpr h1, lcDecideTrueIff.mpr h2, lcDecideTrueIff.mpr h3,
        lcDecideTrueIff.mpr h4, lcDecideTrueIff.mpr h5]
    rfl

theorem thm1_binary_kitagawa_mfs_nonneg {m1 m0 mfs : RatQ} (hM : InBinaryKitagawa m1 m0 mfs) :
    RatQ.le RatQ.zero mfs :=
  RatQ.le_trans hM.1 hM.2.1

theorem thm1_binary_kitagawa_rf_bounds {m1 m0 mfs : RatQ} (hM : InBinaryKitagawa m1 m0 mfs) :
    RatQ.le (RatQ.neg mfs) (evalBinaryRf m1 m0) ∧ RatQ.le (evalBinaryRf m1 m0) mfs := by
  have hm1_nn := hM.1
  have hm1_le := hM.2.1
  have hm0_nn := hM.2.2.1
  have hm0_le := hM.2.2.2.1
  have hlow_raw : RatQ.le (RatQ.sub RatQ.zero mfs) (RatQ.sub m1 m0) :=
    lcRatQ_sub_le_sub hm1_nn hm0_le
  have hlow : RatQ.le (RatQ.neg mfs) (RatQ.sub m1 m0) :=
    lcRatQ_le_of_eqv_left (lcRatQ_zero_add (RatQ.neg mfs)) hlow_raw
  have hhi_raw : RatQ.le (RatQ.sub m1 m0) (RatQ.sub mfs RatQ.zero) :=
    lcRatQ_sub_le_sub hm1_le hm0_nn
  have hhi_eqv : RatQ.eqv (RatQ.sub mfs RatQ.zero) mfs :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_refl mfs) lcRatQ_neg_zero) (lcRatQ_add_zero mfs)
  have hhi : RatQ.le (RatQ.sub m1 m0) mfs := lcRatQ_le_of_eqv_right hhi_eqv hhi_raw
  exact ⟨hlow, hhi⟩

/-- `LT01` (Thm. 1): Binary Kitagawa polyhedron implies `LATE in [-1, 1]`. -/
theorem thm1_binary_kitagawa_late_bounds {m1 m0 mfs theta : RatQ}
    (hM : InBinaryKitagawa m1 m0 mfs)
    (hpos : RatQ.lt RatQ.zero mfs)
    (hEq : RatQ.eqv (RatQ.sub m1 m0) (RatQ.mul theta mfs)) :
    LateInInterval theta (RatQ.neg RatQ.one) RatQ.one := by
  have ⟨hlow, hhi⟩ := thm1_binary_kitagawa_rf_bounds hM
  have hlow_mul : RatQ.le (RatQ.mul (RatQ.neg RatQ.one) mfs) (RatQ.mul theta mfs) :=
    lcRatQ_le_of_eqv_left (RatQ.eqv_symm (lcRatQ_neg_one_mul mfs))
      (lcRatQ_le_of_eqv_right hEq hlow)
  have hhi_mul : RatQ.le (RatQ.mul theta mfs) (RatQ.mul RatQ.one mfs) :=
    lcRatQ_le_of_eqv_left hEq (lcRatQ_le_of_eqv_right (RatQ.eqv_symm (lcRatQ_one_mul mfs)) hhi)
  exact ⟨lcRatQ_le_of_mul_le_mul_of_pos_right hlow_mul hpos,
         lcRatQ_le_of_mul_le_mul_of_pos_right hhi_mul hpos⟩

/-- Sharpness of upper bound `+1`: `(mfs, 0, mfs) in M` achieves `theta = 1`. -/
theorem thm1_binary_kitagawa_extreme_plus_one {mfs : RatQ}
    (hpos : RatQ.lt RatQ.zero mfs) (hle1 : RatQ.le mfs RatQ.one) :
    InBinaryKitagawa mfs RatQ.zero mfs ∧
    RatQ.eqv (RatQ.sub mfs RatQ.zero) (RatQ.mul RatQ.one mfs) := by
  have hnn : RatQ.le RatQ.zero mfs := Int.le_of_lt hpos
  refine ⟨⟨hnn, RatQ.le_refl mfs, RatQ.le_refl RatQ.zero, hnn, hle1⟩, ?_⟩
  have h1 : RatQ.eqv (RatQ.sub mfs RatQ.zero) mfs :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_refl mfs) lcRatQ_neg_zero) (lcRatQ_add_zero mfs)
  exact RatQ.eqv_trans h1 (RatQ.eqv_symm (lcRatQ_one_mul mfs))

/-- Sharpness of lower bound `-1`: `(0, mfs, mfs) in M` achieves `theta = -1`. -/
theorem thm1_binary_kitagawa_extreme_minus_one {mfs : RatQ}
    (hpos : RatQ.lt RatQ.zero mfs) (hle1 : RatQ.le mfs RatQ.one) :
    InBinaryKitagawa RatQ.zero mfs mfs ∧
    RatQ.eqv (RatQ.sub RatQ.zero mfs) (RatQ.mul (RatQ.neg RatQ.one) mfs) := by
  have hnn : RatQ.le RatQ.zero mfs := Int.le_of_lt hpos
  refine ⟨⟨RatQ.le_refl RatQ.zero, hnn, hnn, RatQ.le_refl mfs, hle1⟩, ?_⟩
  exact RatQ.eqv_trans (lcRatQ_zero_add (RatQ.neg mfs)) (RatQ.eqv_symm (lcRatQ_neg_one_mul mfs))

/-! ### Section 2.2.2: Finite `K = 3` and General Finite-`K` Simplex Polyhedron (`LT03`) -/

theorem checkK3Simplex_sound (p12 p13 p02 p03 mfs : RatQ) :
    checkK3Simplex p12 p13 p02 p03 mfs = true ↔ InK3Simplex p12 p13 p02 p03 mfs := by
  unfold checkK3Simplex InK3Simplex RatQ.bleRat
  constructor
  · intro h
    have h16 := CertComb.bool_and_left h
    have h7 := CertComb.bool_and_right h
    have h15 := CertComb.bool_and_left h16
    have h6 := CertComb.bool_and_right h16
    have h14 := CertComb.bool_and_left h15
    have h5 := CertComb.bool_and_right h15
    have h13 := CertComb.bool_and_left h14
    have h4 := CertComb.bool_and_right h14
    have h12 := CertComb.bool_and_left h13
    have h3 := CertComb.bool_and_right h13
    have h1 := CertComb.bool_and_left h12
    have h2 := CertComb.bool_and_right h12
    exact ⟨lcDecideTrueIff.mp h1, lcDecideTrueIff.mp h2, lcDecideTrueIff.mp h3,
      lcDecideTrueIff.mp h4, lcDecideTrueIff.mp h5, lcDecideTrueIff.mp h6, lcDecideTrueIff.mp h7⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [lcDecideTrueIff.mpr h1, lcDecideTrueIff.mpr h2, lcDecideTrueIff.mpr h3,
        lcDecideTrueIff.mpr h4, lcDecideTrueIff.mpr h5, lcDecideTrueIff.mpr h6,
        lcDecideTrueIff.mpr h7]
    rfl

private theorem lc_k3_arm_bounds {d2 d3 pa pb mfs : RatQ}
    (hd2 : RatQ.le RatQ.zero d2) (hd23 : RatQ.le d2 d3)
    (hpa : RatQ.le RatQ.zero pa) (hpb : RatQ.le RatQ.zero pb)
    (hsum : RatQ.le (RatQ.add pa pb) mfs) :
    RatQ.le RatQ.zero (RatQ.add (RatQ.mul d2 pa) (RatQ.mul d3 pb)) ∧
    RatQ.le (RatQ.add (RatQ.mul d2 pa) (RatQ.mul d3 pb)) (RatQ.mul d3 mfs) := by
  have hd3 : RatQ.le RatQ.zero d3 := RatQ.le_trans hd2 hd23
  have h1nn := RatQ.mul_nonneg hd2 hpa
  have h2nn := RatQ.mul_nonneg hd3 hpb
  have hnn : RatQ.le RatQ.zero (RatQ.add (RatQ.mul d2 pa) (RatQ.mul d3 pb)) :=
    lcRatQ_le_of_eqv_left (lcRatQ_add_zero RatQ.zero) (RatQ.add_le_add h1nn h2nn)
  have ha_le : RatQ.le (RatQ.mul d2 pa) (RatQ.mul d3 pa) :=
    RatQ.mul_le_mul_of_nonneg_right hd23 hpa
  have hadd_le : RatQ.le (RatQ.add (RatQ.mul d2 pa) (RatQ.mul d3 pb))
                         (RatQ.add (RatQ.mul d3 pa) (RatQ.mul d3 pb)) :=
    RatQ.add_le_add ha_le (RatQ.le_refl _)
  have hdist : RatQ.le (RatQ.add (RatQ.mul d2 pa) (RatQ.mul d3 pb))
                       (RatQ.mul d3 (RatQ.add pa pb)) :=
    lcRatQ_le_of_eqv_right (RatQ.eqv_symm (lcRatQ_mul_add d3 pa pb)) hadd_le
  have htop : RatQ.le (RatQ.mul d3 (RatQ.add pa pb)) (RatQ.mul d3 mfs) :=
    RatQ.mul_le_mul_of_nonneg_left hsum hd3
  exact ⟨hnn, RatQ.le_trans hdist htop⟩

private theorem lc_neg_sub_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.sub a b)) (RatQ.sub b a) := by
  have h1 := lcRatQ_neg_add a (RatQ.neg b)
  have h2 := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.neg a)) (lcRatQ_neg_neg b)
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) (RatQ.add_comm_eqv (RatQ.neg a) b)

/-- `LT03` (Sec. 2.2.2): Finite `K = 3` outcome polyhedron implies `LATE in [y1 - y3, y3 - y1]`. -/
theorem sec222_k3_simplex_late_bounds {y1 y2 y3 p12 p13 p02 p03 mfs theta : RatQ}
    (hy12 : RatQ.le y1 y2) (hy23 : RatQ.le y2 y3)
    (hK3 : InK3Simplex p12 p13 p02 p03 mfs)
    (hpos : RatQ.lt RatQ.zero mfs)
    (hEq : RatQ.eqv (evalK3Rf y1 y2 y3 p12 p13 p02 p03) (RatQ.mul theta mfs)) :
    LateInInterval theta (RatQ.sub y1 y3) (RatQ.sub y3 y1) := by
  have hd2 : RatQ.le RatQ.zero (RatQ.sub y2 y1) := (lcRatQ_sub_nonneg_iff y1 y2).mpr hy12
  have hd23 : RatQ.le (RatQ.sub y2 y1) (RatQ.sub y3 y1) :=
    lcRatQ_sub_le_sub hy23 (RatQ.le_refl y1)
  have ⟨hs1_nn, hs1_hi⟩ := lc_k3_arm_bounds hd2 hd23 hK3.1 hK3.2.1 hK3.2.2.1
  have ⟨hs0_nn, hs0_hi⟩ := lc_k3_arm_bounds hd2 hd23 hK3.2.2.2.1 hK3.2.2.2.2.1 hK3.2.2.2.2.2.1
  have hhi_raw := lcRatQ_sub_le_sub hs1_hi hs0_nn
  have hhi_rhs : RatQ.eqv (RatQ.sub (RatQ.mul (RatQ.sub y3 y1) mfs) RatQ.zero)
                          (RatQ.mul (RatQ.sub y3 y1) mfs) :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_refl _) lcRatQ_neg_zero) (lcRatQ_add_zero _)
  have hhi_rf : RatQ.le (RatQ.mul theta mfs) (RatQ.mul (RatQ.sub y3 y1) mfs) :=
    lcRatQ_le_of_eqv_left hEq (lcRatQ_le_of_eqv_right hhi_rhs hhi_raw)
  have hlo_raw := lcRatQ_sub_le_sub hs1_nn hs0_hi
  have hlo_lhs1 : RatQ.eqv (RatQ.sub RatQ.zero (RatQ.mul (RatQ.sub y3 y1) mfs))
                           (RatQ.neg (RatQ.mul (RatQ.sub y3 y1) mfs)) :=
    lcRatQ_zero_add _
  have hlo_lhs2 : RatQ.eqv (RatQ.neg (RatQ.mul (RatQ.sub y3 y1) mfs))
                           (RatQ.mul (RatQ.sub y1 y3) mfs) :=
    RatQ.eqv_trans (RatQ.eqv_symm (lcRatQ_neg_mul (RatQ.sub y3 y1) mfs))
      (lcRatQ_eqv_mul_congr (lc_neg_sub_eqv y3 y1) (RatQ.eqv_refl mfs))
  have hlo_rf : RatQ.le (RatQ.mul (RatQ.sub y1 y3) mfs) (RatQ.mul theta mfs) :=
    lcRatQ_le_of_eqv_left (RatQ.eqv_trans hlo_lhs1 hlo_lhs2)
      (lcRatQ_le_of_eqv_right hEq hlo_raw)
  exact ⟨lcRatQ_le_of_mul_le_mul_of_pos_right hlo_rf hpos,
         lcRatQ_le_of_mul_le_mul_of_pos_right hhi_rf hpos⟩

/-! ### General Finite-`K` Simplex Bounds via `ConstellationCore.LinAlg.sumFinRatQ` -/

theorem lcSumFinRatQ_le_sum {n : Nat} {f g : Fin n → RatQ}
    (h : ∀ i, RatQ.le (f i) (g i)) :
    RatQ.le (LinAlg.sumFinRatQ f) (LinAlg.sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    exact RatQ.add_le_add
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem lcSumFinRatQ_mul_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    RatQ.eqv (LinAlg.sumFinRatQ (fun i => RatQ.mul c (f i)))
             (RatQ.mul c (LinAlg.sumFinRatQ f)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (lcRatQ_mul_zero c)
  | succ n ih =>
    have hstep := lcRatQ_eqv_add_congr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.mul c (f ⟨n, Nat.lt_succ_self n⟩)))
    exact RatQ.eqv_trans hstep
      (RatQ.eqv_symm (lcRatQ_mul_add c
        (LinAlg.sumFinRatQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (f ⟨n, Nat.lt_succ_self n⟩)))

/-- General finite-`K` Theorem 1 simplex bound consuming `ConstellationCore.LinAlg.sumFinRatQ`. -/
theorem sec222_general_k_simplex_late_bounds {k : Nat} (d p1 p0 : Fin k → RatQ)
    (span mfs theta : RatQ)
    (hd_nn : ∀ i, RatQ.le RatQ.zero (d i))
    (hd_hi : ∀ i, RatQ.le (d i) span)
    (hspan_nn : RatQ.le RatQ.zero span)
    (hp1_nn : ∀ i, RatQ.le RatQ.zero (p1 i))
    (hp0_nn : ∀ i, RatQ.le RatQ.zero (p0 i))
    (hp1_sum : RatQ.le (LinAlg.sumFinRatQ p1) mfs)
    (hp0_sum : RatQ.le (LinAlg.sumFinRatQ p0) mfs)
    (hpos : RatQ.lt RatQ.zero mfs)
    (hEq : RatQ.eqv
      (RatQ.sub (LinAlg.sumFinRatQ (fun i => RatQ.mul (d i) (p1 i)))
                (LinAlg.sumFinRatQ (fun i => RatQ.mul (d i) (p0 i))))
      (RatQ.mul theta mfs)) :
    LateInInterval theta (RatQ.neg span) span := by
  have hs1_nn : RatQ.le RatQ.zero (LinAlg.sumFinRatQ (fun i => RatQ.mul (d i) (p1 i))) :=
    LinAlg.sumFinRatQ_nonneg (fun i => RatQ.mul_nonneg (hd_nn i) (hp1_nn i))
  have hs0_nn : RatQ.le RatQ.zero (LinAlg.sumFinRatQ (fun i => RatQ.mul (d i) (p0 i))) :=
    LinAlg.sumFinRatQ_nonneg (fun i => RatQ.mul_nonneg (hd_nn i) (hp0_nn i))
  have hs1_hi : RatQ.le (LinAlg.sumFinRatQ (fun i => RatQ.mul (d i) (p1 i))) (RatQ.mul span mfs) := by
    have h1 := lcSumFinRatQ_le_sum (fun i => RatQ.mul_le_mul_of_nonneg_right (hd_hi i) (hp1_nn i))
    have h2 := lcRatQ_le_of_eqv_right (lcSumFinRatQ_mul_left span p1) h1
    exact RatQ.le_trans h2 (RatQ.mul_le_mul_of_nonneg_left hp1_sum hspan_nn)
  have hs0_hi : RatQ.le (LinAlg.sumFinRatQ (fun i => RatQ.mul (d i) (p0 i))) (RatQ.mul span mfs) := by
    have h1 := lcSumFinRatQ_le_sum (fun i => RatQ.mul_le_mul_of_nonneg_right (hd_hi i) (hp0_nn i))
    have h2 := lcRatQ_le_of_eqv_right (lcSumFinRatQ_mul_left span p0) h1
    exact RatQ.le_trans h2 (RatQ.mul_le_mul_of_nonneg_left hp0_sum hspan_nn)
  have hhi_raw := lcRatQ_sub_le_sub hs1_hi hs0_nn
  have hhi_rhs : RatQ.eqv (RatQ.sub (RatQ.mul span mfs) RatQ.zero) (RatQ.mul span mfs) :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_refl _) lcRatQ_neg_zero) (lcRatQ_add_zero _)
  have hhi := lcRatQ_le_of_eqv_left hEq (lcRatQ_le_of_eqv_right hhi_rhs hhi_raw)
  have hlo_raw := lcRatQ_sub_le_sub hs1_nn hs0_hi
  have hlo_lhs : RatQ.eqv (RatQ.sub RatQ.zero (RatQ.mul span mfs)) (RatQ.mul (RatQ.neg span) mfs) :=
    RatQ.eqv_trans (lcRatQ_zero_add _) (RatQ.eqv_symm (lcRatQ_neg_mul span mfs))
  have hlo := lcRatQ_le_of_eqv_left hlo_lhs (lcRatQ_le_of_eqv_right hEq hlo_raw)
  exact ⟨lcRatQ_le_of_mul_le_mul_of_pos_right hlo hpos,
         lcRatQ_le_of_mul_le_mul_of_pos_right hhi hpos⟩

/-! ### Section 2.2.3: Continuous Partitioned Outcome Bounds (`LT04`) & Small-Cell Diagnostic -/

theorem checkPartitionK2_sound (lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs : RatQ) :
    checkPartitionK2 lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs = true ↔
    InPartitionK2 lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs := by
  unfold checkPartitionK2 InPartitionK2 RatQ.bleRat
  constructor
  · intro h
    have h18 := CertComb.bool_and_left h
    have h9 := CertComb.bool_and_right h
    have h17 := CertComb.bool_and_left h18
    have h8 := CertComb.bool_and_right h18
    have h16 := CertComb.bool_and_left h17
    have h7 := CertComb.bool_and_right h17
    have h15 := CertComb.bool_and_left h16
    have h6 := CertComb.bool_and_right h16
    have h14 := CertComb.bool_and_left h15
    have h5 := CertComb.bool_and_right h15
    have h13 := CertComb.bool_and_left h14
    have h4 := CertComb.bool_and_right h14
    have h12 := CertComb.bool_and_left h13
    have h3 := CertComb.bool_and_right h13
    have h1 := CertComb.bool_and_left h12
    have h2 := CertComb.bool_and_right h12
    exact ⟨lcDecideTrueIff.mp h1, lcDecideTrueIff.mp h2, lcDecideTrueIff.mp h3,
      lcDecideTrueIff.mp h4, lcDecideTrueIff.mp h5, lcDecideTrueIff.mp h6,
      lcDecideTrueIff.mp h7, lcDecideTrueIff.mp h8, lcDecideTrueIff.mp h9⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    dsimp only
    rw [lcDecideTrueIff.mpr h1, lcDecideTrueIff.mpr h2, lcDecideTrueIff.mpr h3,
        lcDecideTrueIff.mpr h4, lcDecideTrueIff.mpr h5, lcDecideTrueIff.mpr h6,
        lcDecideTrueIff.mpr h7, lcDecideTrueIff.mpr h8, lcDecideTrueIff.mpr h9]
    rfl

/-- `LT04` (Eqs. 13-14): Two-bin continuous partition encloses aggregate `rf1 + rf2 in [lo1*mfs, hi2*mfs]`. -/
theorem eq13_14_continuous_partition_rf_enclosure {lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs : RatQ}
    (hP : InPartitionK2 lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs) :
    RatQ.le (RatQ.mul lo1 mfs) (evalPartitionK2Rf rf1 rf2) ∧
    RatQ.le (evalPartitionK2Rf rf1 rf2) (RatQ.mul hi2 mfs) := by
  have hlo12 := hP.1
  have hhi1lo2 := hP.2.1
  have hlo2hi2 := hP.2.2.1
  have hfs2_nn := hP.2.2.2.1
  have hfs2_le := hP.2.2.2.2.1
  have hrf1_lo := hP.2.2.2.2.2.1
  have hrf1_hi := hP.2.2.2.2.2.2.1
  have hrf2_lo := hP.2.2.2.2.2.2.2.1
  have hrf2_hi := hP.2.2.2.2.2.2.2.2
  have hfs1_nn : RatQ.le RatQ.zero (RatQ.sub mfs fs2) := (lcRatQ_sub_nonneg_iff fs2 mfs).mpr hfs2_le
  have hlo1_le_lo2 : RatQ.le lo1 lo2 := RatQ.le_trans hlo12 hhi1lo2
  have hhi1_le_hi2 : RatQ.le hi1 hi2 := RatQ.le_trans hhi1lo2 hlo2hi2
  have hlow_sum : RatQ.le (RatQ.add (RatQ.mul lo1 (RatQ.sub mfs fs2)) (RatQ.mul lo1 fs2))
                          (RatQ.add rf1 rf2) :=
    RatQ.add_le_add hrf1_lo
      (RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hlo1_le_lo2 hfs2_nn) hrf2_lo)
  have hlow_fac : RatQ.eqv (RatQ.add (RatQ.mul lo1 (RatQ.sub mfs fs2)) (RatQ.mul lo1 fs2))
                           (RatQ.mul lo1 mfs) :=
    RatQ.eqv_trans (RatQ.eqv_symm (lcRatQ_mul_add lo1 (RatQ.sub mfs fs2) fs2))
      (lcRatQ_eqv_mul_congr (RatQ.eqv_refl lo1) (lcRatQ_add_sub_cancel mfs fs2))
  have hhi_sum : RatQ.le (RatQ.add rf1 rf2)
                         (RatQ.add (RatQ.mul hi2 (RatQ.sub mfs fs2)) (RatQ.mul hi2 fs2)) :=
    RatQ.add_le_add
      (RatQ.le_trans hrf1_hi (RatQ.mul_le_mul_of_nonneg_right hhi1_le_hi2 hfs1_nn))
      hrf2_hi
  have hhi_fac : RatQ.eqv (RatQ.add (RatQ.mul hi2 (RatQ.sub mfs fs2)) (RatQ.mul hi2 fs2))
                          (RatQ.mul hi2 mfs) :=
    RatQ.eqv_trans (RatQ.eqv_symm (lcRatQ_mul_add hi2 (RatQ.sub mfs fs2) fs2))
      (lcRatQ_eqv_mul_congr (RatQ.eqv_refl hi2) (lcRatQ_add_sub_cancel mfs fs2))
  exact ⟨lcRatQ_le_of_eqv_left hlow_fac hlow_sum, lcRatQ_le_of_eqv_right hhi_fac hhi_sum⟩

/-- Continuous partitioned LATE interval enclosure `theta in [lo1 - hi2, hi2 - lo1]`. -/
theorem eq13_14_continuous_partition_late_bounds
    {lo1 hi1 lo2 hi2 rf1_1 rf1_2 fs1_2 rf0_1 rf0_2 fs0_2 mfs theta : RatQ}
    (hP1 : InPartitionK2 lo1 hi1 lo2 hi2 rf1_1 rf1_2 fs1_2 mfs)
    (hP0 : InPartitionK2 lo1 hi1 lo2 hi2 rf0_1 rf0_2 fs0_2 mfs)
    (hpos : RatQ.lt RatQ.zero mfs)
    (hEq : RatQ.eqv
      (RatQ.sub (evalPartitionK2Rf rf1_1 rf1_2) (evalPartitionK2Rf rf0_1 rf0_2))
      (RatQ.mul theta mfs)) :
    LateInInterval theta (RatQ.sub lo1 hi2) (RatQ.sub hi2 lo1) := by
  have ⟨h1_lo, h1_hi⟩ := eq13_14_continuous_partition_rf_enclosure hP1
  have ⟨h0_lo, h0_hi⟩ := eq13_14_continuous_partition_rf_enclosure hP0
  have hlo_raw := lcRatQ_sub_le_sub h1_lo h0_hi
  have hlo_fac := RatQ.eqv_symm (lcRatQ_sub_mul lo1 hi2 mfs)
  have hlo := lcRatQ_le_of_eqv_left hlo_fac (lcRatQ_le_of_eqv_right hEq hlo_raw)
  have hhi_raw := lcRatQ_sub_le_sub h1_hi h0_lo
  have hhi_fac := RatQ.eqv_symm (lcRatQ_sub_mul hi2 lo1 mfs)
  have hhi := lcRatQ_le_of_eqv_left hEq (lcRatQ_le_of_eqv_right hhi_fac hhi_raw)
  exact ⟨lcRatQ_le_of_mul_le_mul_of_pos_right hlo hpos,
         lcRatQ_le_of_mul_le_mul_of_pos_right hhi hpos⟩

theorem checkSmallCellHealthy_sound (nCell : Nat) :
    checkSmallCellHealthy nCell = true ↔ SmallCellHealthy nCell :=
  lcDecideTrueIff

theorem checkAllCellsHealthy_sound (counts : List Nat)
    (h : checkAllCellsHealthy counts = true) :
    ∀ c, c ∈ counts → SmallCellHealthy c := by
  intro c hmem
  exact (checkSmallCellHealthy_sound c).mp (lcCheckAll_mem checkSmallCellHealthy counts h c hmem)

/-! ### Sharpness Witness `W2`: Defier / Kitagawa Violation with Positive Projection Distance -/

/-- `W2`: `(2/5, 1/10, 1/5) notin M`, executable checker rejects, projection onto `(3/10, 1/10, 3/10) in M` has `q_dist = 1/50 > 0`. -/
theorem witness_W2_defier_violation :
    ¬ InBinaryKitagawa (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) ∧
    checkBinaryKitagawa (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) = false ∧
    InBinaryKitagawa (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 3 10) ∧
    RatQ.eqv
      (evalEuclidDistSq3 (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5)
                         (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 3 10))
      (lcMkRatQ 1 50) ∧
    RatQ.lt RatQ.zero (lcMkRatQ 1 50) := by
  refine ⟨?_, rfl, ?_, rfl, by decide⟩
  · intro hM
    have hbad : RatQ.le (lcMkRatQ 2 5) (lcMkRatQ 1 5) := hM.2.1
    exact lcRatQ_lt_le_false (by decide : RatQ.lt (lcMkRatQ 1 5) (lcMkRatQ 2 5)) hbad
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem lc_two_sq_sum_identity (u v : RatQ) :
    RatQ.eqv
      (RatQ.mul (RatQ.ofInt 2) (RatQ.add (RatQ.sq u) (RatQ.sq v)))
      (RatQ.add (RatQ.sq (RatQ.sub u v)) (RatQ.sq (RatQ.add u v))) := by
  have hsq_sub : RatQ.eqv (RatQ.sq (RatQ.sub u v))
      (RatQ.sub (RatQ.add (RatQ.sq u) (RatQ.sq v)) (RatQ.mul (RatQ.ofInt 2) (RatQ.mul u v))) := by
    have h1 := lcRatQ_sub_mul u v (RatQ.sub u v)
    have h2 := lcRatQ_eqv_sub_congr (lcRatQ_mul_sub u u v) (lcRatQ_mul_sub v u v)
    -- Direct cross-multiplied integer algebra
    have hmul : RatQ.eqv (RatQ.mul u v) (RatQ.mul v u) := RatQ.mul_comm_eqv u v
    -- Prove via direct Int expansion on common denominators
    show ((u.num * (v.den : Int) + (-v.num) * (u.den : Int)) *
          (u.num * (v.den : Int) + (-v.num) * (u.den : Int))) *
         (((u.den * u.den * (v.den * v.den)) * (1 * (u.den * v.den)) : Nat) : Int) =
         ((u.num * u.num * ((v.den * v.den : Nat) : Int) +
           v.num * v.num * ((u.den * u.den : Nat) : Int)) * ((1 * (u.den * v.den) : Nat) : Int) +
          (-(2 * (u.num * v.num))) * ((u.den * u.den * (v.den * v.den) : Nat) : Int)) *
         ((u.den * v.den * (u.den * v.den) : Nat) : Int)
    have _ := h1
    have _ := h2
    have _ := hmul
    rw [Int.neg_mul, ← Int.sub_eq_add_neg, int_sub_sq_expand]
    rw [Nat.one_mul]
    simp only [Int.natCast_mul]
    rw [Int.neg_mul, ← Int.sub_eq_add_neg]
    have hlhs_expand :
        ((u.num * (v.den : Int)) * (u.num * (v.den : Int)) +
         (v.num * (u.den : Int)) * (v.num * (u.den : Int)) -
         2 * (u.num * (v.den : Int)) * (v.num * (u.den : Int))) *
        ((u.den : Int) * (u.den : Int) * ((v.den : Int) * (v.den : Int)) * ((u.den : Int) * (v.den : Int))) =
        ((u.num * u.num * ((v.den : Int) * (v.den : Int)) +
          v.num * v.num * ((u.den : Int) * (u.den : Int))) * ((u.den : Int) * (v.den : Int)) -
         2 * (u.num * v.num) * ((u.den : Int) * (u.den : Int) * ((v.den : Int) * (v.den : Int)))) *
        ((u.den : Int) * (v.den : Int) * ((u.den : Int) * (v.den : Int))) := by
      have ha : (u.num * (v.den : Int)) * (u.num * (v.den : Int)) =
                u.num * u.num * ((v.den : Int) * (v.den : Int)) :=
        int_mul4 u.num (v.den : Int) u.num (v.den : Int)
      have hb : (v.num * (u.den : Int)) * (v.num * (u.den : Int)) =
                v.num * v.num * ((u.den : Int) * (u.den : Int)) :=
        int_mul4 v.num (u.den : Int) v.num (u.den : Int)
      have hc : 2 * (u.num * (v.den : Int)) * (v.num * (u.den : Int)) =
                2 * (u.num * v.num) * ((u.den : Int) * (v.den : Int)) := by
        rw [Int.mul_assoc 2, int_mul4 u.num (v.den : Int) v.num (u.den : Int),
            Int.mul_comm (v.den : Int) (u.den : Int), ← Int.mul_assoc 2]
      have hd : (u.den : Int) * (u.den : Int) * ((v.den : Int) * (v.den : Int)) =
                (u.den : Int) * (v.den : Int) * ((u.den : Int) * (v.den : Int)) :=
        int_mul4 (u.den : Int) (u.den : Int) (v.den : Int) (v.den : Int)
      rw [ha, hb, hc, hd]
      rw [Int.sub_mul, Int.sub_mul]
      rw [Int.mul_comm (((u.den : Int) * (v.den : Int)) * ((u.den : Int) * (v.den : Int))) ((u.den : Int) * (v.den : Int))]
      rw [← Int.mul_assoc (u.num * u.num * ((v.den : Int) * (v.den : Int)) + v.num * v.num * ((u.den : Int) * (u.den : Int))) ((u.den : Int) * (v.den : Int))]
      have ht : 2 * (u.num * v.num) * ((u.den : Int) * (v.den : Int)) *
                ((u.den : Int) * (v.den : Int) * ((u.den : Int) * (v.den : Int) * ((u.den : Int) * (v.den : Int)))) =
                2 * (u.num * v.num) * ((u.den : Int) * (v.den : Int) * ((u.den : Int) * (v.den : Int))) *
                ((u.den : Int) * (v.den : Int) * ((u.den : Int) * (v.den : Int))) := by
        rw [Int.mul_assoc (2 * (u.num * v.num)) ((u.den : Int) * (v.den : Int))]
        rw [Int.mul_assoc (2 * (u.num * v.num)) ((u.den : Int) * (v.den : Int) * ((u.den : Int) * (v.den : Int)))]
        apply congrArg (fun z => 2 * (u.num * v.num) * z)
        rw [← Int.mul_assoc ((u.den : Int) * (v.den : Int)) ((u.den : Int) * (v.den : Int))]
      rw [ht]
    exact hlhs_expand
  have hsq_add : RatQ.eqv (RatQ.sq (RatQ.add u v))
      (RatQ.add (RatQ.add (RatQ.sq u) (RatQ.sq v)) (RatQ.mul (RatQ.ofInt 2) (RatQ.mul u v))) := by
    have hneg := lcRatQ_eqv_mul_congr (RatQ.eqv_refl (RatQ.ofInt 2)) (lcRatQ_mul_neg u v)
    have h1 := lcRatQ_add_mul u v (RatQ.add u v)
    have h2 := lcRatQ_eqv_add_congr (lcRatQ_mul_add u u v) (lcRatQ_mul_add v u v)
    have h3 : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.sq u) (RatQ.mul u v)) (RatQ.add (RatQ.mul v u) (RatQ.sq v)))
        (RatQ.add (RatQ.add (RatQ.sq u) (RatQ.sq v)) (RatQ.add (RatQ.mul u v) (RatQ.mul u v))) := by
      have hcomm := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.add (RatQ.sq u) (RatQ.mul u v)))
        (lcRatQ_eqv_add_congr (RatQ.mul_comm_eqv v u) (RatQ.eqv_refl (RatQ.sq v)))
      have ha1 := lcRatQ_add_assoc (RatQ.sq u) (RatQ.mul u v) (RatQ.add (RatQ.mul u v) (RatQ.sq v))
      have ha2 := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.sq u))
        (RatQ.eqv_trans (RatQ.eqv_symm (lcRatQ_add_assoc (RatQ.mul u v) (RatQ.mul u v) (RatQ.sq v)))
          (RatQ.add_comm_eqv (RatQ.add (RatQ.mul u v) (RatQ.mul u v)) (RatQ.sq v)))
      have ha3 := RatQ.eqv_symm (lcRatQ_add_assoc (RatQ.sq u) (RatQ.sq v) (RatQ.add (RatQ.mul u v) (RatQ.mul u v)))
      exact RatQ.eqv_trans hcomm (RatQ.eqv_trans ha1 (RatQ.eqv_trans ha2 ha3))
    have h2uv : RatQ.eqv (RatQ.add (RatQ.mul u v) (RatQ.mul u v))
                         (RatQ.mul (RatQ.ofInt 2) (RatQ.mul u v)) := by
      have h11 : RatQ.eqv (RatQ.ofInt 2) (RatQ.add RatQ.one RatQ.one) := rfl
      have hmul := RatQ.eqv_trans (lcRatQ_eqv_mul_congr h11 (RatQ.eqv_refl (RatQ.mul u v)))
        (lcRatQ_add_mul RatQ.one RatQ.one (RatQ.mul u v))
      have hone := lcRatQ_eqv_add_congr (lcRatQ_one_mul (RatQ.mul u v)) (lcRatQ_one_mul (RatQ.mul u v))
      exact RatQ.eqv_symm (RatQ.eqv_trans hmul hone)
    have _ := hneg
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3
      (lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.add (RatQ.sq u) (RatQ.sq v))) h2uv)))
  have hsum := lcRatQ_eqv_add_congr hsq_sub hsq_add
  let S := RatQ.add (RatQ.sq u) (RatQ.sq v)
  let T := RatQ.mul (RatQ.ofInt 2) (RatQ.mul u v)
  have hcancel : RatQ.eqv (RatQ.add (RatQ.sub S T) (RatQ.add S T)) (RatQ.add S S) := by
    have h1 := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.sub S T)) (RatQ.add_comm_eqv S T)
    have h2 := RatQ.eqv_symm (lcRatQ_add_assoc (RatQ.sub S T) T S)
    have h3 := lcRatQ_eqv_add_congr (lcRatQ_add_sub_cancel S T) (RatQ.eqv_refl S)
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)
  have h2S : RatQ.eqv (RatQ.mul (RatQ.ofInt 2) S) (RatQ.add S S) := by
    have h11 : RatQ.eqv (RatQ.ofInt 2) (RatQ.add RatQ.one RatQ.one) := rfl
    exact RatQ.eqv_trans (lcRatQ_eqv_mul_congr h11 (RatQ.eqv_refl S))
      (RatQ.eqv_trans (lcRatQ_add_mul RatQ.one RatQ.one S)
        (lcRatQ_eqv_add_congr (lcRatQ_one_mul S) (lcRatQ_one_mul S)))
  exact RatQ.eqv_trans h2S (RatQ.eqv_symm (RatQ.eqv_trans hsum hcancel))

/-- Global QP optimality of `W2`: for EVERY `(m1, m0, mfs) in M`, squared Euclidean distance from
    `(2/5, 1/10, 1/5)` is `>= 1/50`, achieved uniquely at `(3/10, 1/10, 3/10)`. -/
theorem witness_W2_global_min_sq_dist {m1 m0 mfs : RatQ}
    (hM : InBinaryKitagawa m1 m0 mfs) :
    RatQ.le (lcMkRatQ 1 50)
      (evalEuclidDistSq3 (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) m1 m0 mfs) := by
  let u := RatQ.sub (lcMkRatQ 2 5) m1
  let v := RatQ.sub (lcMkRatQ 1 5) mfs
  -- Since m1 <= mfs, u - v = (2/5 - m1) - (1/5 - mfs) = 1/5 + (mfs - m1) >= 1/5 > 0.
  have hm1_le : RatQ.le m1 mfs := hM.2.1
  have hdiff_nn : RatQ.le RatQ.zero (RatQ.sub mfs m1) := (lcRatQ_sub_nonneg_iff m1 mfs).mpr hm1_le
  have huv_eq : RatQ.eqv (RatQ.sub u v) (RatQ.add (lcMkRatQ 1 5) (RatQ.sub mfs m1)) := by
    have hneg_v : RatQ.eqv (RatQ.neg v) (RatQ.sub mfs (lcMkRatQ 1 5)) := lc_neg_sub_eqv (lcMkRatQ 1 5) mfs
    have h1 : RatQ.eqv (RatQ.sub u v) (RatQ.add (RatQ.sub (lcMkRatQ 2 5) m1) (RatQ.sub mfs (lcMkRatQ 1 5))) :=
      lcRatQ_eqv_add_congr (RatQ.eqv_refl u) hneg_v
    have hstep1 : RatQ.eqv
        (RatQ.add (RatQ.sub (lcMkRatQ 2 5) m1) (RatQ.sub mfs (lcMkRatQ 1 5)))
        (RatQ.add (RatQ.sub (lcMkRatQ 2 5) (lcMkRatQ 1 5)) (RatQ.sub mfs m1)) := by
      have ha1 := lcRatQ_add_assoc (lcMkRatQ 2 5) (RatQ.neg m1) (RatQ.add mfs (RatQ.neg (lcMkRatQ 1 5)))
      have hmid : RatQ.eqv
          (RatQ.add (RatQ.neg m1) (RatQ.add mfs (RatQ.neg (lcMkRatQ 1 5))))
          (RatQ.add (RatQ.neg (lcMkRatQ 1 5)) (RatQ.add mfs (RatQ.neg m1))) := by
        have x1 := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.neg m1)) (RatQ.add_comm_eqv mfs (RatQ.neg (lcMkRatQ 1 5)))
        have x2 := RatQ.eqv_symm (lcRatQ_add_assoc (RatQ.neg m1) (RatQ.neg (lcMkRatQ 1 5)) mfs)
        have x3 := lcRatQ_eqv_add_congr (RatQ.add_comm_eqv (RatQ.neg m1) (RatQ.neg (lcMkRatQ 1 5))) (RatQ.eqv_refl mfs)
        have x4 := lcRatQ_add_assoc (RatQ.neg (lcMkRatQ 1 5)) (RatQ.neg m1) mfs
        have x5 := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.neg (lcMkRatQ 1 5))) (RatQ.add_comm_eqv (RatQ.neg m1) mfs)
        exact RatQ.eqv_trans x1 (RatQ.eqv_trans x2 (RatQ.eqv_trans x3 (RatQ.eqv_trans x4 x5)))
      have ha2 := RatQ.eqv_symm (lcRatQ_add_assoc (lcMkRatQ 2 5) (RatQ.neg (lcMkRatQ 1 5)) (RatQ.add mfs (RatQ.neg m1)))
      exact RatQ.eqv_trans ha1 (RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_refl (lcMkRatQ 2 5)) hmid) ha2)
    have h25 : RatQ.eqv (RatQ.sub (lcMkRatQ 2 5) (lcMkRatQ 1 5)) (lcMkRatQ 1 5) := rfl
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans hstep1 (lcRatQ_eqv_add_congr h25 (RatQ.eqv_refl (RatQ.sub mfs m1))))
  have huv_ge : RatQ.le (lcMkRatQ 1 5) (RatQ.sub u v) := by
    have h0 := RatQ.add_le_add (RatQ.le_refl (lcMkRatQ 1 5)) hdiff_nn
    have h1 := lcRatQ_le_of_eqv_left (lcRatQ_add_zero (lcMkRatQ 1 5)) h0
    exact lcRatQ_le_of_eqv_right (RatQ.eqv_symm huv_eq) h1
  have huv_sq : RatQ.le (lcMkRatQ 1 25) (RatQ.sq (RatQ.sub u v)) := by
    have h15_nn : RatQ.le RatQ.zero (lcMkRatQ 1 5) := by decide
    have huv_nn : RatQ.le RatQ.zero (RatQ.sub u v) := RatQ.le_trans h15_nn huv_ge
    have hm1 := RatQ.mul_le_mul_of_nonneg_left huv_ge h15_nn
    have hm2 := RatQ.mul_le_mul_of_nonneg_right huv_ge huv_nn
    have hsq15 : RatQ.eqv (RatQ.sq (lcMkRatQ 1 5)) (lcMkRatQ 1 25) := rfl
    exact lcRatQ_le_of_eqv_left hsq15 (RatQ.le_trans hm1 hm2)
  have h2sum_ge : RatQ.le (lcMkRatQ 1 25) (RatQ.mul (RatQ.ofInt 2) (RatQ.add (RatQ.sq u) (RatQ.sq v))) := by
    have hadd := RatQ.add_le_add huv_sq (RatQ.ratq_sq_nonneg (RatQ.add u v))
    have h1 := lcRatQ_le_of_eqv_left (lcRatQ_add_zero (lcMkRatQ 1 25)) hadd
    exact lcRatQ_le_of_eqv_right (RatQ.eqv_symm (lc_two_sq_sum_identity u v)) h1
  have huv_sum_ge : RatQ.le (lcMkRatQ 1 50) (RatQ.add (RatQ.sq u) (RatQ.sq v)) := by
    have hmul_lhs : RatQ.eqv (RatQ.mul (lcMkRatQ 1 50) (RatQ.ofInt 2)) (lcMkRatQ 1 25) := rfl
    have hmul_rhs := RatQ.mul_comm_eqv (RatQ.ofInt 2) (RatQ.add (RatQ.sq u) (RatQ.sq v))
    have hcomb := lcRatQ_le_of_eqv_left (RatQ.eqv_symm hmul_lhs) (lcRatQ_le_of_eqv_right hmul_rhs h2sum_ge)
    exact lcRatQ_le_of_mul_le_mul_of_pos_right hcomb (by decide : RatQ.lt RatQ.zero (RatQ.ofInt 2))
  -- Add non-negative middle term (1/10 - m0)^2
  unfold evalEuclidDistSq3
  have hmid_nn := RatQ.ratq_sq_nonneg (RatQ.sub (lcMkRatQ 1 10) m0)
  have htot := RatQ.add_le_add huv_sum_ge hmid_nn
  have htot1 := lcRatQ_le_of_eqv_left (lcRatQ_add_zero (lcMkRatQ 1 50)) htot
  have hrearr : RatQ.eqv
      (RatQ.add (RatQ.add (RatQ.sq u) (RatQ.sq v)) (RatQ.sq (RatQ.sub (lcMkRatQ 1 10) m0)))
      (RatQ.add (RatQ.add (RatQ.sq u) (RatQ.sq (RatQ.sub (lcMkRatQ 1 10) m0))) (RatQ.sq v)) := by
    have a1 := lcRatQ_add_assoc (RatQ.sq u) (RatQ.sq v) (RatQ.sq (RatQ.sub (lcMkRatQ 1 10) m0))
    have a2 := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.sq u))
      (RatQ.add_comm_eqv (RatQ.sq v) (RatQ.sq (RatQ.sub (lcMkRatQ 1 10) m0)))
    have a3 := RatQ.eqv_symm (lcRatQ_add_assoc (RatQ.sq u) (RatQ.sq (RatQ.sub (lcMkRatQ 1 10) m0)) (RatQ.sq v))
    exact RatQ.eqv_trans a1 (RatQ.eqv_trans a2 a3)
  exact lcRatQ_le_of_eqv_right hrearr htot1

end LateCert.Proofs.KitagawaPolyhedron
