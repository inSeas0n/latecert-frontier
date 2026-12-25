/-
  LateCert.Proofs.Compositional — Joint 5-Pillar Capstone & ConstellationCore.WireJson Hygiene
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import LateCert.Proofs.KitagawaPolyhedron
import LateCert.Proofs.WeakIvLinearNull
import LateCert.Proofs.SchurSufficientStat
import LateCert.Proofs.ConstrainedLrAndCi
import LateCert.Proofs.Channel1Bridge

namespace LateCert.Proofs.Compositional

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open LateCert.Spec
open LateCert.RatQAlgebra
open LateCert.Proofs.KitagawaPolyhedron
open LateCert.Proofs.WeakIvLinearNull
open LateCert.Proofs.SchurSufficientStat
open LateCert.Proofs.ConstrainedLrAndCi
open LateCert.Proofs.Channel1Bridge

/-- Joint 5-pillar capstone conjoining P1 (Kitagawa bounds), P2 (Weak-IV linear null + origin totality),
    P3 (explicit bilinear Schur orthogonality + matrix inverse), P4 (polyhedral-nesting LR non-negativity
    + end-to-end estimator CI containment), and P5 (Channel-1 bounded LATE). -/
theorem latecert_five_pillar_crown
    (Q : RatQ → RatQ → RatQ → RatQ)
    {m1 m0 mfs theta0 qFull qNullHat cv : RatQ}
    (S : SymMat3)
    (hAdm : Channel1CohortAdmissible m1 m0 mfs)
    (hSigPos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0))
    (hFullMin : ∀ a b c, InBinaryKitagawa a b c → RatQ.le qFull (Q a b c))
    (hNullHatMin : ∀ a b c, InBinaryKitagawaNull a b c (evalConstrainedTheta m1 m0 mfs hAdm.1) →
      RatQ.le qNullHat (Q a b c))
    (hCv : RatQ.le RatQ.zero cv) :
    -- P1: Constrained LATE lies in [-1, 1]
    LateInInterval (evalConstrainedTheta m1 m0 mfs hAdm.1) (RatQ.neg RatQ.one) RatQ.one ∧
    -- P2: Origin lies in M(theta0) for arbitrary theta0 & linear null holds at constrained estimator
    InBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero theta0 ∧
    LinearNullHolds m1 m0 mfs (evalConstrainedTheta m1 m0 mfs hAdm.1) ∧
    -- P3: Exact Schur orthogonality (bilinear + algebraic) and C*B*A = I_3
    SchurOrthogonal (evalSchurCov12 S theta0 hSigPos) (evalSchurCov13 S theta0 hSigPos) ∧
    (let l2 := evalLambda2 S theta0 hSigPos
     let l3 := evalLambda3 S theta0 hSigPos
     let r := applyBA3 theta0 l2 l3 m1 m0 mfs
     let ix := applyC3 theta0 l2 l3 r.1 r.2.1 r.2.2
     MatrixInverse3x3 m1 m0 mfs ix.1 ix.2.1 ix.2.2) ∧
    -- P4: End-to-end polyhedral-nesting LR non-negativity & constrained estimator in CI_{1-alpha}
    RatQ.le RatQ.zero (evalLrStat (Q m1 m0 mfs) qFull) ∧
    checkInCi (evalLrStat qNullHat (Q m1 m0 mfs)) cv = true ∧
    -- P5: Channel-1 IV/LATE cohort stays bounded in [-1, 1]
    LateInInterval (evalWaldRatio m1 m0 mfs hAdm.1) (RatQ.neg RatQ.one) RatQ.one := by
  have hM : InBinaryKitagawa m1 m0 mfs := channel1_admissible_implies_binary_kitagawa hAdm
  have ⟨hEstNull, hEstInt⟩ := sec24_constrained_estimator_in_null hM hAdm.1
  have ⟨_, hEstInCi⟩ := sec24_constrained_estimator_min_in_ci Q hM hAdm.1 hNullHatMin hCv
  refine ⟨hEstInt, eq7_zero_origin_universal_in_null theta0, hEstNull.2,
    lemma1_schur_orthogonality S theta0 hSigPos,
    lemma1_matrix_inverse_C_BA theta0 (evalLambda2 S theta0 hSigPos) (evalLambda3 S theta0 hSigPos) m1 m0 mfs,
    eq10_lr_nonneg_from_subset_min Q qFull m1 m0 mfs (evalConstrainedTheta m1 m0 mfs hAdm.1) hFullMin hEstNull,
    hEstInCi,
    channel1_iv_late_polyhedral_sound hAdm⟩

/-- Combined sharpness witness theorem bundling W1 (weak-IV), W2 (defier), and W3 (4.5x AR lift). -/
theorem latecert_three_witnesses_hold :
    InBinaryKitagawaNull RatQ.zero RatQ.zero RatQ.zero (lcMkRatQ 17 3) ∧
    ¬ InBinaryKitagawa (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) ∧
    RatQ.eqv
      (evalEuclidDistSq3 (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) RatQ.zero RatQ.zero RatQ.zero)
      (RatQ.mul (lcMkRatQ 9 2)
        (evalArStat3 lcIdSymMat3 (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (RatQ.ofInt 2)
          (by decide))) :=
  ⟨witness_W1_weak_iv_zero_first_stage.1,
   witness_W2_defier_violation.1,
   witness_W3_boundary_lr_dominates_ar.2.2.2.2.2⟩

/-- Wire-JSON LF-safety theorem consuming `ConstellationCore.WireJson.escapeJsonChars_noRawCrLf`. -/
theorem latecert_wire_json_lf_hygiene (cs : List Char) :
    WireJson.noRawCrLfChars (WireJson.escapeJsonChars cs) = true :=
  WireJson.escapeJsonChars_noRawCrLf cs

end LateCert.Proofs.Compositional
