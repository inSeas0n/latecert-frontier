/-
  Challenge — Palomar Mirror of Headline 5-Pillar LATE Theorems, Sharpness Witnesses W1-W3,
  and Channel-1 Connectome v10 Bridge (`arXiv:2611.21496`).
  Restates 27 anonymous headline examples and pins 54 domain theorems via
  `#guard_msgs (whitespace := lax) in #print axioms` confirming strictly <= {propext}
  (16 zero-axiom [], 38 [propext], 0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 native_decide).
-/
import LateCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.WireJson
open LateCert.Spec
open LateCert.RatQAlgebra
open LateCert.Proofs.KitagawaPolyhedron
open LateCert.Proofs.WeakIvLinearNull
open LateCert.Proofs.SchurSufficientStat
open LateCert.Proofs.ConstrainedLrAndCi
open LateCert.Proofs.Channel1Bridge
open LateCert.Proofs.Compositional

/-! ### Pillar 1: Kitagawa Polyhedron (Thm. 1, Sec. 2.2.1-2.2.3, LT01/LT03/LT04/W2) -/

example (m1 m0 mfs : RatQ) :
    checkBinaryKitagawa m1 m0 mfs = true ↔ InBinaryKitagawa m1 m0 mfs :=
  checkBinaryKitagawa_sound m1 m0 mfs

example {m1 m0 mfs theta : RatQ} (hM : InBinaryKitagawa m1 m0 mfs)
    (hpos : RatQ.lt RatQ.zero mfs)
    (hEq : RatQ.eqv (RatQ.sub m1 m0) (RatQ.mul theta mfs)) :
    LateInInterval theta (RatQ.neg RatQ.one) RatQ.one :=
  thm1_binary_kitagawa_late_bounds hM hpos hEq

example {y1 y2 y3 p12 p13 p02 p03 mfs theta : RatQ}
    (hy12 : RatQ.le y1 y2) (hy23 : RatQ.le y2 y3)
    (hK3 : InK3Simplex p12 p13 p02 p03 mfs) (hpos : RatQ.lt RatQ.zero mfs)
    (hEq : RatQ.eqv (evalK3Rf y1 y2 y3 p12 p13 p02 p03) (RatQ.mul theta mfs)) :
    LateInInterval theta (RatQ.sub y1 y3) (RatQ.sub y3 y1) :=
  sec222_k3_simplex_late_bounds hy12 hy23 hK3 hpos hEq

example {k : Nat} (d p1 p0 : Fin k → RatQ) (span mfs theta : RatQ)
    (hd_nn : ∀ i, RatQ.le RatQ.zero (d i)) (hd_hi : ∀ i, RatQ.le (d i) span)
    (hspan_nn : RatQ.le RatQ.zero span)
    (hp1_nn : ∀ i, RatQ.le RatQ.zero (p1 i)) (hp0_nn : ∀ i, RatQ.le RatQ.zero (p0 i))
    (hp1_sum : RatQ.le (LinAlg.sumFinRatQ p1) mfs)
    (hp0_sum : RatQ.le (LinAlg.sumFinRatQ p0) mfs)
    (hpos : RatQ.lt RatQ.zero mfs)
    (hEq : RatQ.eqv
      (RatQ.sub (LinAlg.sumFinRatQ (fun i => RatQ.mul (d i) (p1 i)))
                (LinAlg.sumFinRatQ (fun i => RatQ.mul (d i) (p0 i))))
      (RatQ.mul theta mfs)) :
    LateInInterval theta (RatQ.neg span) span :=
  sec222_general_k_simplex_late_bounds d p1 p0 span mfs theta
    hd_nn hd_hi hspan_nn hp1_nn hp0_nn hp1_sum hp0_sum hpos hEq

example {lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs : RatQ}
    (hP : InPartitionK2 lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs) :
    RatQ.le (RatQ.mul lo1 mfs) (evalPartitionK2Rf rf1 rf2) ∧
    RatQ.le (evalPartitionK2Rf rf1 rf2) (RatQ.mul hi2 mfs) :=
  eq13_14_continuous_partition_rf_enclosure hP

example :
    ¬ InBinaryKitagawa (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) ∧
    checkBinaryKitagawa (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) = false ∧
    InBinaryKitagawa (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 3 10) ∧
    RatQ.eqv
      (evalEuclidDistSq3 (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5)
                         (lcMkRatQ 3 10) (lcMkRatQ 1 10) (lcMkRatQ 3 10))
      (lcMkRatQ 1 50) ∧
    RatQ.lt RatQ.zero (lcMkRatQ 1 50) :=
  witness_W2_defier_violation

example {m1 m0 mfs : RatQ} (hM : InBinaryKitagawa m1 m0 mfs) :
    RatQ.le (lcMkRatQ 1 50)
      (evalEuclidDistSq3 (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) m1 m0 mfs) :=
  witness_W2_global_min_sq_dist hM

/-! ### Pillar 2: Weak-IV Linear Null Equivalence & Totality (Eqs. 3, 7, 12, 15, LT02/W1) -/

example {m1 m0 mfs theta0 : RatQ} (hpos : RatQ.lt RatQ.zero mfs) :
    RatQ.eqv (evalWaldRatio m1 m0 mfs hpos) theta0 ↔ LinearNullHolds m1 m0 mfs theta0 :=
  eq7_weak_iv_linear_null_equiv hpos

example (theta0 : RatQ) :
    InBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero theta0 :=
  eq7_zero_origin_universal_in_null theta0

example {m1 m0 mfs theta0 : RatQ} (hgt : RatQ.lt RatQ.one theta0)
    (hN : InBinaryKitagawaNull m1 m0 mfs theta0) :
    RatQ.eqv m1 RatQ.zero ∧ RatQ.eqv m0 RatQ.zero ∧ RatQ.eqv mfs RatQ.zero :=
  eq7_out_of_range_gt_one_collapses_null hgt hN

example {m1 m0 mfs theta0 : RatQ} (hlt : RatQ.lt theta0 (RatQ.neg RatQ.one))
    (hN : InBinaryKitagawaNull m1 m0 mfs theta0) :
    RatQ.eqv m1 RatQ.zero ∧ RatQ.eqv m0 RatQ.zero ∧ RatQ.eqv mfs RatQ.zero :=
  eq7_out_of_range_lt_neg_one_collapses_null hlt hN

example :
    InBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero (lcMkRatQ 17 3) ∧
    checkBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero (lcMkRatQ 17 3) = true :=
  witness_W1_weak_iv_zero_first_stage

/-! ### Pillar 3: Exact Schur-Complement Sufficient Statistic (Lemma 1 & Eq. 11, LT05/LT06) -/

example (S : SymMat3) (theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) :
    SchurOrthogonal (evalSchurCov12 S theta0 hpos) (evalSchurCov13 S theta0 hpos) :=
  lemma1_schur_orthogonality S theta0 hpos

example (S : SymMat3) (theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) :
    let l2 := evalLambda2 S theta0 hpos
    let l3 := evalLambda3 S theta0 hpos
    let cov12 := evalBilin3 S RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
      (RatQ.sub RatQ.zero (RatQ.mul l2 RatQ.one))
      (RatQ.sub RatQ.one (RatQ.mul l2 (RatQ.neg RatQ.one)))
      (RatQ.sub RatQ.zero (RatQ.mul l2 (RatQ.neg theta0)))
    let cov13 := evalBilin3 S RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
      (RatQ.sub RatQ.zero (RatQ.mul l3 RatQ.one))
      (RatQ.sub RatQ.zero (RatQ.mul l3 (RatQ.neg RatQ.one)))
      (RatQ.sub RatQ.one (RatQ.mul l3 (RatQ.neg theta0)))
    SchurOrthogonal cov12 cov13 :=
  lemma1_schur_bilinear_orthogonality S theta0 hpos

example (theta0 l2 l3 x1 x2 x3 : RatQ) :
    let r := applyBA3 theta0 l2 l3 x1 x2 x3
    let ix := applyC3 theta0 l2 l3 r.1 r.2.1 r.2.2
    MatrixInverse3x3 x1 x2 x3 ix.1 ix.2.1 ix.2.2 :=
  lemma1_matrix_inverse_C_BA theta0 l2 l3 x1 x2 x3

example (theta0 l2 l3 r1 r2 r3 : RatQ) :
    let x := applyC3 theta0 l2 l3 r1 r2 r3
    let ir := applyBA3 theta0 l2 l3 x.1 x.2.1 x.2.2
    MatrixInverse3x3 r1 r2 r3 ir.1 ir.2.1 ir.2.2 :=
  lemma1_matrix_inverse_BA_C theta0 l2 l3 r1 r2 r3

example (th l2 l3 : Int) (i j : Fin 3) :
    LinAlg.matMul (lcMatC3Int th l2 l3)
      (LinAlg.matMul (lcMatB3Int l2 l3) (lcMatA3Int th)) i j = lcMatI3Int i j :=
  lemma1_integer_CBA_matMul_id th l2 l3 i j

/-! ### Pillar 4: Constrained LR Non-Negativity, CI Containment & AR Dominance (LT07-LT09/W3) -/

example (qNull qFull : RatQ) : LrNonnegSpec qNull qFull :=
  eq10_lr_nonneg_from_nesting qNull qFull

example {t1 t0 tfs : RatQ} (hM : InBinaryKitagawa t1 t0 tfs) (hpos : RatQ.lt RatQ.zero tfs) :
    InBinaryKitagawaNull t1 t0 tfs (evalConstrainedTheta t1 t0 tfs hpos) ∧
    LateInInterval (evalConstrainedTheta t1 t0 tfs hpos) (RatQ.neg RatQ.one) RatQ.one :=
  sec24_constrained_estimator_in_null hM hpos

example (lrAtHat cv : RatQ) : CiContainsEstimatorSpec lrAtHat cv :=
  sec24_constrained_estimator_in_clr_ci lrAtHat cv

example (Q : RatQ → RatQ → RatQ → RatQ) {t1 t0 tfs qNull cv : RatQ}
    (hM : InBinaryKitagawa t1 t0 tfs) (hpos : RatQ.lt RatQ.zero tfs)
    (hNullMin : ∀ a b c, InBinaryKitagawaNull a b c (evalConstrainedTheta t1 t0 tfs hpos) →
      RatQ.le qNull (Q a b c))
    (hCv : RatQ.le RatQ.zero cv) :
    RatQ.le (evalLrStat qNull (Q t1 t0 tfs)) cv ∧
    checkInCi (evalLrStat qNull (Q t1 t0 tfs)) cv = true :=
  sec24_constrained_estimator_min_in_ci Q hM hpos hNullMin hCv

example (Q : RatQ → RatQ → RatQ → RatQ) (qUnconstNull m1 m0 mfs theta0 : RatQ)
    (hUncMin : ∀ a b c, LinearNullHolds a b c theta0 → RatQ.le qUnconstNull (Q a b c))
    (hConMem : InBinaryKitagawaNull m1 m0 mfs theta0) :
    RatQ.le qUnconstNull (Q m1 m0 mfs) :=
  sec224_constrained_null_dominates_ar Q qUnconstNull m1 m0 mfs theta0 hUncMin hConMem

example :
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
             (RatQ.mul (lcMkRatQ 9 2) (evalArStat3 lcIdSymMat3 m m m th0 hpos)) :=
  witness_W3_boundary_lr_dominates_ar

/-! ### Pillar 5 & Compositional Capstone (LT10 + Crown + WireJson) -/

example {ittY1 ittY0 ittX : RatQ} (hAdm : Channel1CohortAdmissible ittY1 ittY0 ittX) :
    LateInInterval (evalWaldRatio ittY1 ittY0 ittX hAdm.1) (RatQ.neg RatQ.one) RatQ.one :=
  channel1_iv_late_polyhedral_sound hAdm

example (rows : List CohortIVRow) (h : checkAllChannel1Cohorts rows = true) :
    ∀ row, row ∈ rows →
      Channel1CohortAdmissible row.ittY1 row.ittY0 row.ittX ∧ SmallCellHealthy row.nCellMin :=
  channel1_all_cohorts_sound rows h

example :
    InBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero (lcMkRatQ 17 3) ∧
    ¬ InBinaryKitagawa (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) ∧
    RatQ.eqv
      (evalEuclidDistSq3 (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) RatQ.zero RatQ.zero RatQ.zero)
      (RatQ.mul (lcMkRatQ 9 2)
        (evalArStat3 lcIdSymMat3 (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (RatQ.ofInt 2)
          (by decide))) :=
  latecert_three_witnesses_hold

example (cs : List Char) :
    WireJson.noRawCrLfChars (WireJson.escapeJsonChars cs) = true :=
  latecert_wire_json_lf_hygiene cs

/-! ### Palomar `#guard_msgs` Axiom Ceiling Pins (54 Domain Theorems, strictly <= {propext}) -/

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.checkBinaryKitagawa_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.checkBinaryKitagawa_sound

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_mfs_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_mfs_nonneg

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_rf_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_rf_bounds

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_late_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_late_bounds

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_extreme_plus_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_extreme_plus_one

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_extreme_minus_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.thm1_binary_kitagawa_extreme_minus_one

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.checkK3Simplex_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.checkK3Simplex_sound

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.sec222_k3_simplex_late_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.sec222_k3_simplex_late_bounds

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.sec222_general_k_simplex_late_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.sec222_general_k_simplex_late_bounds

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.checkPartitionK2_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.checkPartitionK2_sound

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.eq13_14_continuous_partition_rf_enclosure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.eq13_14_continuous_partition_rf_enclosure

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.eq13_14_continuous_partition_late_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.eq13_14_continuous_partition_late_bounds

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.checkSmallCellHealthy_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.checkSmallCellHealthy_sound

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.checkAllCellsHealthy_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.checkAllCellsHealthy_sound

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.witness_W2_defier_violation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.witness_W2_defier_violation

/-- info: 'LateCert.Proofs.KitagawaPolyhedron.witness_W2_global_min_sq_dist' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.KitagawaPolyhedron.witness_W2_global_min_sq_dist

/-- info: 'LateCert.Proofs.WeakIvLinearNull.checkLinearNull_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.checkLinearNull_sound

/-- info: 'LateCert.Proofs.WeakIvLinearNull.checkBinaryKitagawaNull_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.checkBinaryKitagawaNull_sound

/-- info: 'LateCert.Proofs.WeakIvLinearNull.eq7_weak_iv_linear_null_equiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.eq7_weak_iv_linear_null_equiv

/-- info: 'LateCert.Proofs.WeakIvLinearNull.eq7_zero_origin_universal_in_null' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.eq7_zero_origin_universal_in_null

/-- info: 'LateCert.Proofs.WeakIvLinearNull.eq7_null_subset_polyhedron' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.eq7_null_subset_polyhedron

/-- info: 'LateCert.Proofs.WeakIvLinearNull.eq7_out_of_range_gt_one_collapses_null' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.eq7_out_of_range_gt_one_collapses_null

/-- info: 'LateCert.Proofs.WeakIvLinearNull.eq7_out_of_range_lt_neg_one_collapses_null' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.eq7_out_of_range_lt_neg_one_collapses_null

/-- info: 'LateCert.Proofs.WeakIvLinearNull.eq12_k3_linear_null_equiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.eq12_k3_linear_null_equiv

/-- info: 'LateCert.Proofs.WeakIvLinearNull.eq15_partition_linear_null_equiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.eq15_partition_linear_null_equiv

/-- info: 'LateCert.Proofs.WeakIvLinearNull.witness_W1_weak_iv_zero_first_stage' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.WeakIvLinearNull.witness_W1_weak_iv_zero_first_stage

/-- info: 'LateCert.Proofs.SchurSufficientStat.lemma1_schur_orthogonality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.SchurSufficientStat.lemma1_schur_orthogonality

/-- info: 'LateCert.Proofs.SchurSufficientStat.lemma1_schur_bilinear_orthogonality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.SchurSufficientStat.lemma1_schur_bilinear_orthogonality

/-- info: 'LateCert.Proofs.SchurSufficientStat.lemma1_matrix_inverse_C_BA' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.SchurSufficientStat.lemma1_matrix_inverse_C_BA

/-- info: 'LateCert.Proofs.SchurSufficientStat.lemma1_matrix_inverse_BA_C' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.SchurSufficientStat.lemma1_matrix_inverse_BA_C

/-- info: 'LateCert.Proofs.SchurSufficientStat.lemma1_r1_zero_under_null' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.SchurSufficientStat.lemma1_r1_zero_under_null

/-- info: 'LateCert.Proofs.SchurSufficientStat.lemma1_ar_stat_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.SchurSufficientStat.lemma1_ar_stat_nonneg

/-- info: 'LateCert.Proofs.SchurSufficientStat.lemma1_ar_stat_zero_under_null' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.SchurSufficientStat.lemma1_ar_stat_zero_under_null

/-- info: 'LateCert.Proofs.SchurSufficientStat.lemma1_integer_CBA_matMul_id' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.SchurSufficientStat.lemma1_integer_CBA_matMul_id

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.checkInCi_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.checkInCi_sound

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.checkClrReject_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.checkClrReject_sound

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.eq10_lr_nonneg_from_nesting' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.eq10_lr_nonneg_from_nesting

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.eq10_lr_nonneg_from_subset_min' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.eq10_lr_nonneg_from_subset_min

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.sec24_constrained_estimator_in_null' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.sec24_constrained_estimator_in_null

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.sec24_constrained_estimator_in_clr_ci' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.sec24_constrained_estimator_in_clr_ci

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.sec24_constrained_estimator_checkInCi_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.sec24_constrained_estimator_checkInCi_true

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.sec24_constrained_estimator_min_in_ci' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.sec24_constrained_estimator_min_in_ci

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.sec25_zero_first_stage_full_ci' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.sec25_zero_first_stage_full_ci

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.sec224_constrained_null_dominates_ar' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.sec224_constrained_null_dominates_ar

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.sec24_eta_floor_nonrejection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.sec24_eta_floor_nonrejection

/-- info: 'LateCert.Proofs.ConstrainedLrAndCi.witness_W3_boundary_lr_dominates_ar' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.ConstrainedLrAndCi.witness_W3_boundary_lr_dominates_ar

/-- info: 'LateCert.Proofs.Channel1Bridge.checkChannel1Admissible_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.Channel1Bridge.checkChannel1Admissible_sound

/-- info: 'LateCert.Proofs.Channel1Bridge.channel1_admissible_implies_binary_kitagawa' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.Channel1Bridge.channel1_admissible_implies_binary_kitagawa

/-- info: 'LateCert.Proofs.Channel1Bridge.channel1_iv_late_polyhedral_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.Channel1Bridge.channel1_iv_late_polyhedral_sound

/-- info: 'LateCert.Proofs.Channel1Bridge.channel1_gate_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.Channel1Bridge.channel1_gate_sound

/-- info: 'LateCert.Proofs.Channel1Bridge.channel1_all_cohorts_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.Channel1Bridge.channel1_all_cohorts_sound

/-- info: 'LateCert.Proofs.Compositional.latecert_five_pillar_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.Compositional.latecert_five_pillar_crown

/-- info: 'LateCert.Proofs.Compositional.latecert_three_witnesses_hold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.Compositional.latecert_three_witnesses_hold

/-- info: 'LateCert.Proofs.Compositional.latecert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms LateCert.Proofs.Compositional.latecert_wire_json_lf_hygiene
