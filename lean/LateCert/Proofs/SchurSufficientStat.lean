/-
  LateCert.Proofs.SchurSufficientStat — Pillar 3 Formal Proofs (Lemma 1 & Eq. 11, LT05/LT06)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import LateCert.Spec.SchurSufficientStat
import LateCert.RatQAlgebra

namespace LateCert.Proofs.SchurSufficientStat

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open LateCert.Spec
open LateCert.RatQAlgebra

/-- `LT05` (Lemma 1): Exact Schur-complement orthogonality `Cov(r_1, r_2) = 0` and `Cov(r_1, r_3) = 0`. -/
theorem lemma1_schur_orthogonality (S : SymMat3) (theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) :
    SchurOrthogonal (evalSchurCov12 S theta0 hpos) (evalSchurCov13 S theta0 hpos) := by
  unfold SchurOrthogonal evalSchurCov12 evalSchurCov13 evalLambda2 evalLambda3
  have h12 : RatQ.eqv
      (RatQ.sub (evalSigmaR2 S theta0)
        (RatQ.mul (RatQ.divPos (evalSigmaR2 S theta0) (evalSigmaTheta1 S theta0) hpos)
                  (evalSigmaTheta1 S theta0)))
      RatQ.zero := by
    have hc := lcRatQ_divPos_mul_cancel (evalSigmaR2 S theta0) (evalSigmaTheta1 S theta0) hpos
    exact RatQ.eqv_trans
      (lcRatQ_eqv_sub_congr (RatQ.eqv_refl (evalSigmaR2 S theta0)) hc)
      (lcRatQ_sub_self (evalSigmaR2 S theta0))
  have h13 : RatQ.eqv
      (RatQ.sub (evalSigmaR3 S theta0)
        (RatQ.mul (RatQ.divPos (evalSigmaR3 S theta0) (evalSigmaTheta1 S theta0) hpos)
                  (evalSigmaTheta1 S theta0)))
      RatQ.zero := by
    have hc := lcRatQ_divPos_mul_cancel (evalSigmaR3 S theta0) (evalSigmaTheta1 S theta0) hpos
    exact RatQ.eqv_trans
      (lcRatQ_eqv_sub_congr (RatQ.eqv_refl (evalSigmaR3 S theta0)) hc)
      (lcRatQ_sub_self (evalSigmaR3 S theta0))
  exact ⟨h12, h13⟩

private theorem lc_bilin3_right_sub (S : SymMat3) (u1 u2 u3 a1 a2 a3 b1 b2 b3 : RatQ) :
    RatQ.eqv
      (evalBilin3 S u1 u2 u3 (RatQ.sub a1 b1) (RatQ.sub a2 b2) (RatQ.sub a3 b3))
      (RatQ.sub (evalBilin3 S u1 u2 u3 a1 a2 a3) (evalBilin3 S u1 u2 u3 b1 b2 b3)) := by
  have sub3 : ∀ p1 p2 p3 q1 q2 q3 : RatQ,
      RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.sub p1 q1) (RatQ.sub p2 q2)) (RatQ.sub p3 q3))
        (RatQ.sub (RatQ.add (RatQ.add p1 p2) p3) (RatQ.add (RatQ.add q1 q2) q3)) := by
    intro p1 p2 p3 q1 q2 q3
    have pair : ∀ x1 x2 y1 y2 : RatQ,
        RatQ.eqv (RatQ.add (RatQ.sub x1 y1) (RatQ.sub x2 y2))
                 (RatQ.sub (RatQ.add x1 x2) (RatQ.add y1 y2)) := by
      intro x1 x2 y1 y2
      have h1 := lcRatQ_add_assoc x1 (RatQ.neg y1) (RatQ.add x2 (RatQ.neg y2))
      have h2 : RatQ.eqv (RatQ.add (RatQ.neg y1) (RatQ.add x2 (RatQ.neg y2)))
                         (RatQ.add x2 (RatQ.add (RatQ.neg y1) (RatQ.neg y2))) := by
        have t1 := RatQ.eqv_symm (lcRatQ_add_assoc (RatQ.neg y1) x2 (RatQ.neg y2))
        have t2 := lcRatQ_eqv_add_congr (RatQ.add_comm_eqv (RatQ.neg y1) x2) (RatQ.eqv_refl (RatQ.neg y2))
        have t3 := lcRatQ_add_assoc x2 (RatQ.neg y1) (RatQ.neg y2)
        exact RatQ.eqv_trans t1 (RatQ.eqv_trans t2 t3)
      have h3 := RatQ.eqv_symm (lcRatQ_add_assoc x1 x2 (RatQ.add (RatQ.neg y1) (RatQ.neg y2)))
      have h4 := lcRatQ_eqv_add_congr (RatQ.eqv_refl (RatQ.add x1 x2)) (RatQ.eqv_symm (lcRatQ_neg_add y1 y2))
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_refl x1) h2) (RatQ.eqv_trans h3 h4))
    exact RatQ.eqv_trans (lcRatQ_eqv_add_congr (pair p1 p2 q1 q2) (RatQ.eqv_refl _))
      (pair (RatQ.add p1 p2) p3 (RatQ.add q1 q2) q3)
  unfold evalBilin3
  have r1 : RatQ.eqv
      (RatQ.add (RatQ.add (RatQ.mul S.s11 (RatQ.sub a1 b1)) (RatQ.mul S.s12 (RatQ.sub a2 b2)))
                (RatQ.mul S.s13 (RatQ.sub a3 b3)))
      (RatQ.sub
        (RatQ.add (RatQ.add (RatQ.mul S.s11 a1) (RatQ.mul S.s12 a2)) (RatQ.mul S.s13 a3))
        (RatQ.add (RatQ.add (RatQ.mul S.s11 b1) (RatQ.mul S.s12 b2)) (RatQ.mul S.s13 b3))) :=
    RatQ.eqv_trans
      (lcRatQ_eqv_add_congr
        (lcRatQ_eqv_add_congr (lcRatQ_mul_sub S.s11 a1 b1) (lcRatQ_mul_sub S.s12 a2 b2))
        (lcRatQ_mul_sub S.s13 a3 b3))
      (sub3 _ _ _ _ _ _)
  have r2 : RatQ.eqv
      (RatQ.add (RatQ.add (RatQ.mul S.s12 (RatQ.sub a1 b1)) (RatQ.mul S.s22 (RatQ.sub a2 b2)))
                (RatQ.mul S.s23 (RatQ.sub a3 b3)))
      (RatQ.sub
        (RatQ.add (RatQ.add (RatQ.mul S.s12 a1) (RatQ.mul S.s22 a2)) (RatQ.mul S.s23 a3))
        (RatQ.add (RatQ.add (RatQ.mul S.s12 b1) (RatQ.mul S.s22 b2)) (RatQ.mul S.s23 b3))) :=
    RatQ.eqv_trans
      (lcRatQ_eqv_add_congr
        (lcRatQ_eqv_add_congr (lcRatQ_mul_sub S.s12 a1 b1) (lcRatQ_mul_sub S.s22 a2 b2))
        (lcRatQ_mul_sub S.s23 a3 b3))
      (sub3 _ _ _ _ _ _)
  have r3 : RatQ.eqv
      (RatQ.add (RatQ.add (RatQ.mul S.s13 (RatQ.sub a1 b1)) (RatQ.mul S.s23 (RatQ.sub a2 b2)))
                (RatQ.mul S.s33 (RatQ.sub a3 b3)))
      (RatQ.sub
        (RatQ.add (RatQ.add (RatQ.mul S.s13 a1) (RatQ.mul S.s23 a2)) (RatQ.mul S.s33 a3))
        (RatQ.add (RatQ.add (RatQ.mul S.s13 b1) (RatQ.mul S.s23 b2)) (RatQ.mul S.s33 b3))) :=
    RatQ.eqv_trans
      (lcRatQ_eqv_add_congr
        (lcRatQ_eqv_add_congr (lcRatQ_mul_sub S.s13 a1 b1) (lcRatQ_mul_sub S.s23 a2 b2))
        (lcRatQ_mul_sub S.s33 a3 b3))
      (sub3 _ _ _ _ _ _)
  exact RatQ.eqv_trans
    (lcRatQ_eqv_add_congr
      (lcRatQ_eqv_add_congr
        (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl u1) r1) (lcRatQ_mul_sub u1 _ _))
        (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl u2) r2) (lcRatQ_mul_sub u2 _ _)))
      (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl u3) r3) (lcRatQ_mul_sub u3 _ _)))
    (sub3 _ _ _ _ _ _)

private theorem lc_bilin3_right_scale (S : SymMat3) (c u1 u2 u3 v1 v2 v3 : RatQ) :
    RatQ.eqv
      (evalBilin3 S u1 u2 u3 (RatQ.mul c v1) (RatQ.mul c v2) (RatQ.mul c v3))
      (RatQ.mul c (evalBilin3 S u1 u2 u3 v1 v2 v3)) := by
  have fac : ∀ a b : RatQ, RatQ.eqv (RatQ.mul a (RatQ.mul c b)) (RatQ.mul c (RatQ.mul a b)) := by
    intro a b
    exact RatQ.eqv_trans (RatQ.eqv_symm (lcRatQ_mul_assoc a c b))
      (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.mul_comm_eqv a c) (RatQ.eqv_refl b))
        (lcRatQ_mul_assoc c a b))
  have row : ∀ a1 a2 a3 : RatQ,
      RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.mul a1 (RatQ.mul c v1)) (RatQ.mul a2 (RatQ.mul c v2)))
                  (RatQ.mul a3 (RatQ.mul c v3)))
        (RatQ.mul c (RatQ.add (RatQ.add (RatQ.mul a1 v1) (RatQ.mul a2 v2)) (RatQ.mul a3 v3))) := by
    intro a1 a2 a3
    have h1 := lcRatQ_eqv_add_congr
      (lcRatQ_eqv_add_congr (fac a1 v1) (fac a2 v2)) (fac a3 v3)
    have h2 := lcRatQ_eqv_add_congr
      (RatQ.eqv_symm (lcRatQ_mul_add c (RatQ.mul a1 v1) (RatQ.mul a2 v2)))
      (RatQ.eqv_refl (RatQ.mul c (RatQ.mul a3 v3)))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2
      (RatQ.eqv_symm (lcRatQ_mul_add c (RatQ.add (RatQ.mul a1 v1) (RatQ.mul a2 v2)) (RatQ.mul a3 v3))))
  unfold evalBilin3
  have t1 := RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl u1) (row S.s11 S.s12 S.s13)) (fac u1 _)
  have t2 := RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl u2) (row S.s12 S.s22 S.s23)) (fac u2 _)
  have t3 := RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl u3) (row S.s13 S.s23 S.s33)) (fac u3 _)
  exact RatQ.eqv_trans
    (lcRatQ_eqv_add_congr (lcRatQ_eqv_add_congr t1 t2) t3)
    (RatQ.eqv_trans
      (lcRatQ_eqv_add_congr (RatQ.eqv_symm (lcRatQ_mul_add c _ _)) (RatQ.eqv_refl _))
      (RatQ.eqv_symm (lcRatQ_mul_add c _ _)))

private theorem lc_bilin3_R_e2 (S : SymMat3) (theta0 : RatQ) :
    RatQ.eqv (evalBilin3 S RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0) RatQ.zero RatQ.one RatQ.zero)
             (evalSigmaR2 S theta0) := by
  unfold evalBilin3 evalSigmaR2
  have z1 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul S.s11 RatQ.zero) (RatQ.mul S.s12 RatQ.one)) (RatQ.mul S.s13 RatQ.zero)) S.s12 :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_trans (lcRatQ_eqv_add_congr (lcRatQ_mul_zero _) (lcRatQ_mul_one _)) (lcRatQ_zero_add _)) (lcRatQ_mul_zero _)) (lcRatQ_add_zero _)
  have z2 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul S.s12 RatQ.zero) (RatQ.mul S.s22 RatQ.one)) (RatQ.mul S.s23 RatQ.zero)) S.s22 :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_trans (lcRatQ_eqv_add_congr (lcRatQ_mul_zero _) (lcRatQ_mul_one _)) (lcRatQ_zero_add _)) (lcRatQ_mul_zero _)) (lcRatQ_add_zero _)
  have z3 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul S.s13 RatQ.zero) (RatQ.mul S.s23 RatQ.one)) (RatQ.mul S.s33 RatQ.zero)) S.s23 :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_trans (lcRatQ_eqv_add_congr (lcRatQ_mul_zero _) (lcRatQ_mul_one _)) (lcRatQ_zero_add _)) (lcRatQ_mul_zero _)) (lcRatQ_add_zero _)
  exact lcRatQ_eqv_add_congr
    (lcRatQ_eqv_add_congr
      (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl _) z1) (lcRatQ_one_mul _))
      (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl _) z2) (lcRatQ_neg_one_mul _)))
    (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl _) z3) (lcRatQ_neg_mul theta0 S.s23))

private theorem lc_bilin3_R_e3 (S : SymMat3) (theta0 : RatQ) :
    RatQ.eqv (evalBilin3 S RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0) RatQ.zero RatQ.zero RatQ.one)
             (evalSigmaR3 S theta0) := by
  unfold evalBilin3 evalSigmaR3
  have z1 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul S.s11 RatQ.zero) (RatQ.mul S.s12 RatQ.zero)) (RatQ.mul S.s13 RatQ.one)) S.s13 :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_trans (lcRatQ_eqv_add_congr (lcRatQ_mul_zero _) (lcRatQ_mul_zero _)) (lcRatQ_add_zero _)) (lcRatQ_mul_one _)) (lcRatQ_zero_add _)
  have z2 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul S.s12 RatQ.zero) (RatQ.mul S.s22 RatQ.zero)) (RatQ.mul S.s23 RatQ.one)) S.s23 :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_trans (lcRatQ_eqv_add_congr (lcRatQ_mul_zero _) (lcRatQ_mul_zero _)) (lcRatQ_add_zero _)) (lcRatQ_mul_one _)) (lcRatQ_zero_add _)
  have z3 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul S.s13 RatQ.zero) (RatQ.mul S.s23 RatQ.zero)) (RatQ.mul S.s33 RatQ.one)) S.s33 :=
    RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_trans (lcRatQ_eqv_add_congr (lcRatQ_mul_zero _) (lcRatQ_mul_zero _)) (lcRatQ_add_zero _)) (lcRatQ_mul_one _)) (lcRatQ_zero_add _)
  exact lcRatQ_eqv_add_congr
    (lcRatQ_eqv_add_congr
      (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl _) z1) (lcRatQ_one_mul _))
      (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl _) z2) (lcRatQ_neg_one_mul _)))
    (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl _) z3) (lcRatQ_neg_mul theta0 S.s33))

private theorem lc_bilin3_R_R (S : SymMat3) (theta0 : RatQ) :
    RatQ.eqv
      (evalBilin3 S RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
                    RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0))
      (evalSigmaTheta1 S theta0) := by
  unfold evalBilin3 evalSigmaTheta1 evalSigmaR1 evalSigmaR2 evalSigmaR3
  have row : ∀ a b c : RatQ,
      RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.mul a RatQ.one) (RatQ.mul b (RatQ.neg RatQ.one))) (RatQ.mul c (RatQ.neg theta0)))
        (RatQ.sub (RatQ.sub a b) (RatQ.mul theta0 c)) := by
    intro a b c
    exact lcRatQ_eqv_add_congr
      (lcRatQ_eqv_add_congr (lcRatQ_mul_one a) (RatQ.eqv_trans (lcRatQ_mul_neg b RatQ.one) (lcRatQ_eqv_neg_congr (lcRatQ_mul_one b))))
      (RatQ.eqv_trans (lcRatQ_mul_neg c theta0) (lcRatQ_eqv_neg_congr (RatQ.mul_comm_eqv c theta0)))
  exact lcRatQ_eqv_add_congr
    (lcRatQ_eqv_add_congr
      (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl _) (row S.s11 S.s12 S.s13)) (lcRatQ_one_mul _))
      (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl _) (row S.s12 S.s22 S.s23)) (lcRatQ_neg_one_mul _)))
    (RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl _) (row S.s13 S.s23 S.s33)) (lcRatQ_neg_mul theta0 _))

/-- Explicit bilinear-form Schur orthogonality: `R(theta0)' Sigma (e_k - lambda_k R(theta0)) = 0` for `k = 2, 3`. -/
theorem lemma1_schur_bilinear_orthogonality (S : SymMat3) (theta0 : RatQ)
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
    SchurOrthogonal cov12 cov13 := by
  have ⟨h12, h13⟩ := lemma1_schur_orthogonality S theta0 hpos
  let l2 := evalLambda2 S theta0 hpos
  let l3 := evalLambda3 S theta0 hpos
  have hc12 : RatQ.eqv
      (evalBilin3 S RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
        (RatQ.sub RatQ.zero (RatQ.mul l2 RatQ.one))
        (RatQ.sub RatQ.one (RatQ.mul l2 (RatQ.neg RatQ.one)))
        (RatQ.sub RatQ.zero (RatQ.mul l2 (RatQ.neg theta0))))
      (evalSchurCov12 S theta0 hpos) := by
    have hsub := lc_bilin3_right_sub S RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
      RatQ.zero RatQ.one RatQ.zero
      (RatQ.mul l2 RatQ.one) (RatQ.mul l2 (RatQ.neg RatQ.one)) (RatQ.mul l2 (RatQ.neg theta0))
    have hsc := lc_bilin3_right_scale S l2 RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
      RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
    exact RatQ.eqv_trans hsub
      (lcRatQ_eqv_sub_congr (lc_bilin3_R_e2 S theta0)
        (RatQ.eqv_trans hsc (lcRatQ_eqv_mul_congr (RatQ.eqv_refl l2) (lc_bilin3_R_R S theta0))))
  have hc13 : RatQ.eqv
      (evalBilin3 S RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
        (RatQ.sub RatQ.zero (RatQ.mul l3 RatQ.one))
        (RatQ.sub RatQ.zero (RatQ.mul l3 (RatQ.neg RatQ.one)))
        (RatQ.sub RatQ.one (RatQ.mul l3 (RatQ.neg theta0))))
      (evalSchurCov13 S theta0 hpos) := by
    have hsub := lc_bilin3_right_sub S RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
      RatQ.zero RatQ.zero RatQ.one
      (RatQ.mul l3 RatQ.one) (RatQ.mul l3 (RatQ.neg RatQ.one)) (RatQ.mul l3 (RatQ.neg theta0))
    have hsc := lc_bilin3_right_scale S l3 RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
      RatQ.one (RatQ.neg RatQ.one) (RatQ.neg theta0)
    exact RatQ.eqv_trans hsub
      (lcRatQ_eqv_sub_congr (lc_bilin3_R_e3 S theta0)
        (RatQ.eqv_trans hsc (lcRatQ_eqv_mul_congr (RatQ.eqv_refl l3) (lc_bilin3_R_R S theta0))))
  exact ⟨RatQ.eqv_trans hc12 h12, RatQ.eqv_trans hc13 h13⟩

/-- `LT06` (Lemma 1): Exact left-inverse identity `C(theta0) (B(theta0) A(theta0) x) = x`. -/
theorem lemma1_matrix_inverse_C_BA (theta0 l2 l3 x1 x2 x3 : RatQ) :
    let r := applyBA3 theta0 l2 l3 x1 x2 x3
    let ix := applyC3 theta0 l2 l3 r.1 r.2.1 r.2.2
    MatrixInverse3x3 x1 x2 x3 ix.1 ix.2.1 ix.2.2 := by
  dsimp only [applyBA3, applyC3, evalLinearNullRes, MatrixInverse3x3]
  let r1 := RatQ.sub (RatQ.sub x1 x2) (RatQ.mul theta0 x3)
  have hx2 : RatQ.eqv (RatQ.add (RatQ.sub x2 (RatQ.mul l2 r1)) (RatQ.mul l2 r1)) x2 :=
    lcRatQ_add_sub_cancel x2 (RatQ.mul l2 r1)
  have hx3 : RatQ.eqv (RatQ.add (RatQ.sub x3 (RatQ.mul l3 r1)) (RatQ.mul l3 r1)) x3 :=
    lcRatQ_add_sub_cancel x3 (RatQ.mul l3 r1)
  have hx1_step1 :
      RatQ.eqv
        (RatQ.add (RatQ.add r1 (RatQ.add (RatQ.sub x2 (RatQ.mul l2 r1)) (RatQ.mul l2 r1)))
                  (RatQ.mul theta0 (RatQ.add (RatQ.sub x3 (RatQ.mul l3 r1)) (RatQ.mul l3 r1))))
        (RatQ.add (RatQ.add r1 x2) (RatQ.mul theta0 x3)) :=
    lcRatQ_eqv_add_congr
      (lcRatQ_eqv_add_congr (RatQ.eqv_refl r1) hx2)
      (lcRatQ_eqv_mul_congr (RatQ.eqv_refl theta0) hx3)
  have hx1_step2 : RatQ.eqv (RatQ.add (RatQ.add r1 x2) (RatQ.mul theta0 x3)) x1 := by
    have hcomm : RatQ.eqv (RatQ.add (RatQ.add r1 x2) (RatQ.mul theta0 x3))
                          (RatQ.add (RatQ.add r1 (RatQ.mul theta0 x3)) x2) := by
      have ha1 := lcRatQ_add_assoc r1 x2 (RatQ.mul theta0 x3)
      have hc := lcRatQ_eqv_add_congr (RatQ.eqv_refl r1) (RatQ.add_comm_eqv x2 (RatQ.mul theta0 x3))
      have ha2 := RatQ.eqv_symm (lcRatQ_add_assoc r1 (RatQ.mul theta0 x3) x2)
      exact RatQ.eqv_trans ha1 (RatQ.eqv_trans hc ha2)
    have hcancel1 : RatQ.eqv (RatQ.add r1 (RatQ.mul theta0 x3)) (RatQ.sub x1 x2) :=
      lcRatQ_add_sub_cancel (RatQ.sub x1 x2) (RatQ.mul theta0 x3)
    have hstep := lcRatQ_eqv_add_congr hcancel1 (RatQ.eqv_refl x2)
    exact RatQ.eqv_trans hcomm (RatQ.eqv_trans hstep (lcRatQ_add_sub_cancel x1 x2))
  exact ⟨RatQ.eqv_trans hx1_step1 hx1_step2, hx2, hx3⟩

/-- Lemma 1 right-inverse identity `B(theta0) A(theta0) (C(theta0) r) = r`. -/
theorem lemma1_matrix_inverse_BA_C (theta0 l2 l3 r1 r2 r3 : RatQ) :
    let x := applyC3 theta0 l2 l3 r1 r2 r3
    let ir := applyBA3 theta0 l2 l3 x.1 x.2.1 x.2.2
    MatrixInverse3x3 r1 r2 r3 ir.1 ir.2.1 ir.2.2 := by
  dsimp only [applyBA3, applyC3, evalLinearNullRes, MatrixInverse3x3]
  let x2 := RatQ.add r2 (RatQ.mul l2 r1)
  let x3 := RatQ.add r3 (RatQ.mul l3 r1)
  have hir1_a : RatQ.eqv
      (RatQ.sub (RatQ.add (RatQ.add r1 x2) (RatQ.mul theta0 x3)) x2)
      (RatQ.add r1 (RatQ.mul theta0 x3)) := by
    have h1 := lcRatQ_add_assoc r1 x2 (RatQ.mul theta0 x3)
    have h2 := lcRatQ_eqv_add_congr (RatQ.eqv_refl r1) (RatQ.add_comm_eqv x2 (RatQ.mul theta0 x3))
    have h3 := RatQ.eqv_symm (lcRatQ_add_assoc r1 (RatQ.mul theta0 x3) x2)
    have hcomb := RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)
    exact RatQ.eqv_trans (lcRatQ_eqv_sub_congr hcomb (RatQ.eqv_refl x2))
      (lcRatQ_sub_add_cancel_right (RatQ.add r1 (RatQ.mul theta0 x3)) x2)
  have hir1 : RatQ.eqv
      (RatQ.sub (RatQ.sub (RatQ.add (RatQ.add r1 x2) (RatQ.mul theta0 x3)) x2) (RatQ.mul theta0 x3))
      r1 :=
    RatQ.eqv_trans
      (lcRatQ_eqv_sub_congr hir1_a (RatQ.eqv_refl (RatQ.mul theta0 x3)))
      (lcRatQ_sub_add_cancel_right r1 (RatQ.mul theta0 x3))
  have hir2 : RatQ.eqv
      (RatQ.sub x2 (RatQ.mul l2
        (RatQ.sub (RatQ.sub (RatQ.add (RatQ.add r1 x2) (RatQ.mul theta0 x3)) x2) (RatQ.mul theta0 x3))))
      r2 :=
    RatQ.eqv_trans
      (lcRatQ_eqv_sub_congr (RatQ.eqv_refl x2) (lcRatQ_eqv_mul_congr (RatQ.eqv_refl l2) hir1))
      (lcRatQ_sub_add_cancel_right r2 (RatQ.mul l2 r1))
  have hir3 : RatQ.eqv
      (RatQ.sub x3 (RatQ.mul l3
        (RatQ.sub (RatQ.sub (RatQ.add (RatQ.add r1 x2) (RatQ.mul theta0 x3)) x2) (RatQ.mul theta0 x3))))
      r3 :=
    RatQ.eqv_trans
      (lcRatQ_eqv_sub_congr (RatQ.eqv_refl x3) (lcRatQ_eqv_mul_congr (RatQ.eqv_refl l3) hir1))
      (lcRatQ_sub_add_cancel_right r3 (RatQ.mul l3 r1))
  exact ⟨hir1, hir2, hir3⟩

/-- Under `H_0`, `r_1 = 0` and sufficient statistic `U(theta0) = (m0, mfs)`. -/
theorem lemma1_r1_zero_under_null {m1 m0 mfs theta0 l2 l3 : RatQ}
    (hN : LinearNullHolds m1 m0 mfs theta0) :
    let r := applyBA3 theta0 l2 l3 m1 m0 mfs
    RatQ.eqv r.1 RatQ.zero ∧ RatQ.eqv r.2.1 m0 ∧ RatQ.eqv r.2.2 mfs := by
  dsimp only [applyBA3]
  have hr1 : RatQ.eqv (evalLinearNullRes m1 m0 mfs theta0) RatQ.zero := hN
  have hl2z : RatQ.eqv (RatQ.mul l2 (evalLinearNullRes m1 m0 mfs theta0)) RatQ.zero :=
    RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl l2) hr1) (lcRatQ_mul_zero l2)
  have hl3z : RatQ.eqv (RatQ.mul l3 (evalLinearNullRes m1 m0 mfs theta0)) RatQ.zero :=
    RatQ.eqv_trans (lcRatQ_eqv_mul_congr (RatQ.eqv_refl l3) hr1) (lcRatQ_mul_zero l3)
  have hr2 : RatQ.eqv (RatQ.sub m0 (RatQ.mul l2 (evalLinearNullRes m1 m0 mfs theta0))) m0 :=
    RatQ.eqv_trans (lcRatQ_eqv_sub_congr (RatQ.eqv_refl m0) hl2z)
      (RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_refl m0) lcRatQ_neg_zero) (lcRatQ_add_zero m0))
  have hr3 : RatQ.eqv (RatQ.sub mfs (RatQ.mul l3 (evalLinearNullRes m1 m0 mfs theta0))) mfs :=
    RatQ.eqv_trans (lcRatQ_eqv_sub_congr (RatQ.eqv_refl mfs) hl3z)
      (RatQ.eqv_trans (lcRatQ_eqv_add_congr (RatQ.eqv_refl mfs) lcRatQ_neg_zero) (lcRatQ_add_zero mfs))
  exact ⟨hr1, hr2, hr3⟩

/-- Unconstrained Anderson-Rubin statistic is always non-negative. -/
theorem lemma1_ar_stat_nonneg (S : SymMat3) (m1 m0 mfs theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) :
    RatQ.le RatQ.zero (evalArStat3 S m1 m0 mfs theta0 hpos) :=
  lcRatQ_divPos_nonneg (RatQ.ratq_sq_nonneg _) hpos

/-- Under `H_0`, the Anderson-Rubin statistic vanishes identically. -/
theorem lemma1_ar_stat_zero_under_null (S : SymMat3) {m1 m0 mfs theta0 : RatQ}
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0))
    (hN : LinearNullHolds m1 m0 mfs theta0) :
    RatQ.eqv (evalArStat3 S m1 m0 mfs theta0 hpos) RatQ.zero := by
  unfold evalArStat3
  rw [lcRatQ_divPos_eqv_iff _ _ RatQ.zero hpos]
  have hsq : RatQ.eqv (RatQ.sq (evalLinearNullRes m1 m0 mfs theta0)) RatQ.zero :=
    RatQ.eqv_trans (lcRatQ_eqv_mul_congr hN hN) (lcRatQ_mul_zero RatQ.zero)
  exact RatQ.eqv_trans hsq (RatQ.eqv_symm (lcRatQ_zero_mul _))

/-! ### Direct `ConstellationCore.LinAlg.matMul` 3x3 Matrix Inverse Identity -/

private theorem lc_int_c_ba_01 (th l2 l3 : Int) :
    (0 + (1 + l2 + th * l3) * (0 + 1 * -1 + 0 * 1 + 0 * 0) +
      1 * (0 + -l2 * -1 + 1 * 1 + 0 * 0)) +
    th * (0 + -l3 * -1 + 0 * 1 + 0 * 0) = 0 := by
  simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.mul_neg, Int.neg_neg]
  rw [Int.neg_add, Int.neg_add]
  rw [Int.add_assoc (-1) (-l2) (-(th * l3))]
  rw [Int.add_assoc (-1 + (-l2 + -(th * l3))) (l2 + 1) (th * l3)]
  rw [Int.add_comm (l2 + 1) (th * l3)]
  rw [← Int.add_assoc (-1 + (-l2 + -(th * l3))) (th * l3) (l2 + 1)]
  rw [Int.add_assoc (-1) (-l2 + -(th * l3)) (th * l3)]
  rw [Int.add_assoc (-l2) (-(th * l3)) (th * l3), Int.add_left_neg, Int.add_zero]
  rw [Int.add_assoc (-1) (-l2) (l2 + 1), ← Int.add_assoc (-l2) l2 1, Int.add_left_neg,
      Int.zero_add, Int.add_left_neg]

private theorem lc_int_c_ba_02 (th l2 l3 : Int) :
    (0 + (1 + l2 + th * l3) * (0 + 1 * -th + 0 * 0 + 0 * 1) +
      1 * (0 + -l2 * -th + 1 * 0 + 0 * 1)) +
    th * (0 + -l3 * -th + 0 * 0 + 1 * 1) = 0 := by
  simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.mul_neg, Int.neg_mul, Int.neg_neg]
  rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.neg_add, Int.neg_add, Int.mul_add, Int.mul_one]
  have h1 : l3 * th = th * l3 := Int.mul_comm l3 th
  rw [h1, Int.mul_comm th (th * l3)]
  rw [Int.add_assoc (-th) (-(l2 * th)) (-(th * l3 * th))]
  rw [Int.add_assoc (-th + (-(l2 * th) + -(th * l3 * th))) (l2 * th) (th * l3 * th + th)]
  rw [Int.add_left_comm (l2 * th) (th * l3 * th) th]
  rw [← Int.add_assoc (-th + (-(l2 * th) + -(th * l3 * th))) (th * l3 * th) (l2 * th + th)]
  rw [Int.add_assoc (-th) (-(l2 * th) + -(th * l3 * th)) (th * l3 * th)]
  rw [Int.add_assoc (-(l2 * th)) (-(th * l3 * th)) (th * l3 * th), Int.add_left_neg, Int.add_zero]
  rw [Int.add_assoc (-th) (-(l2 * th)) (l2 * th + th), ← Int.add_assoc (-(l2 * th)) (l2 * th) th,
      Int.add_left_neg, Int.zero_add, Int.add_left_neg]

private theorem lc_int_c_ba_00 (th l2 l3 : Int) :
    (0 + (1 + l2 + th * l3) * (0 + 1 * 1 + 0 * 0 + 0 * 0) +
      1 * (0 + -l2 * 1 + 1 * 0 + 0 * 0)) +
    th * (0 + -l3 * 1 + 0 * 0 + 1 * 0) = 1 := by
  simp only [Int.zero_add, Int.add_zero, Int.mul_zero, Int.one_mul, Int.mul_one, Int.mul_neg]
  rw [Int.add_assoc (1 + l2) (th * l3) (-l2), Int.add_comm (th * l3) (-l2)]
  rw [← Int.add_assoc (1 + l2) (-l2) (th * l3), Int.add_assoc 1 l2 (-l2),
      Int.add_right_neg, Int.add_zero]
  rw [Int.add_assoc 1 (th * l3) (-(th * l3)), Int.add_right_neg, Int.add_zero]

private theorem lc_int_c_ba_10 (l2 l3 : Int) :
    (0 + l2 * (0 + 1 * 1 + 0 * 0 + 0 * 0) + 1 * (0 + -l2 * 1 + 1 * 0 + 0 * 0)) +
    0 * (0 + -l3 * 1 + 0 * 0 + 1 * 0) = 0 := by
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.mul_neg, Int.add_right_neg]

private theorem lc_int_c_ba_11 (l2 l3 : Int) :
    (0 + l2 * (0 + 1 * -1 + 0 * 1 + 0 * 0) + 1 * (0 + -l2 * -1 + 1 * 1 + 0 * 0)) +
    0 * (0 + -l3 * -1 + 0 * 1 + 0 * 0) = 1 := by
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.mul_neg, Int.neg_neg]
  rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]

private theorem lc_int_c_ba_12 (th l2 l3 : Int) :
    (0 + l2 * (0 + 1 * -th + 0 * 0 + 0 * 1) + 1 * (0 + -l2 * -th + 1 * 0 + 0 * 1)) +
    0 * (0 + -l3 * -th + 0 * 0 + 1 * 1) = 0 := by
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.add_left_neg]

private theorem lc_int_c_ba_20 (l2 l3 : Int) :
    (0 + l3 * (0 + 1 * 1 + 0 * 0 + 0 * 0) + 0 * (0 + -l2 * 1 + 1 * 0 + 0 * 0)) +
    1 * (0 + -l3 * 1 + 0 * 0 + 1 * 0) = 0 := by
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.mul_neg, Int.neg_zero, Int.add_right_neg]

private theorem lc_int_c_ba_21 (l2 l3 : Int) :
    (0 + l3 * (0 + 1 * -1 + 0 * 1 + 0 * 0) + 0 * (0 + -l2 * -1 + 1 * 1 + 0 * 0)) +
    1 * (0 + -l3 * -1 + 0 * 1 + 0 * 0) = 0 := by
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.mul_neg, Int.neg_neg, Int.add_left_neg]

private theorem lc_int_c_ba_22 (th l2 l3 : Int) :
    (0 + l3 * (0 + 1 * -th + 0 * 0 + 0 * 1) + 0 * (0 + -l2 * -th + 1 * 0 + 0 * 1)) +
    1 * (0 + -l3 * -th + 0 * 0 + 1 * 1) = 1 := by
  simp only [Int.zero_add, Int.add_zero, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.mul_neg, Int.neg_mul, Int.neg_neg]
  rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]

/-- Direct `ConstellationCore.LinAlg.matMul` 3x3 matrix inverse `C * (B * A) = I_3`. -/
theorem lemma1_integer_CBA_matMul_id (th l2 l3 : Int) (i j : Fin 3) :
    LinAlg.matMul (lcMatC3Int th l2 l3)
      (LinAlg.matMul (lcMatB3Int l2 l3) (lcMatA3Int th)) i j = lcMatI3Int i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact lc_int_c_ba_00 th l2 l3
  | ⟨0, _⟩, ⟨1, _⟩ => exact lc_int_c_ba_01 th l2 l3
  | ⟨0, _⟩, ⟨2, _⟩ => exact lc_int_c_ba_02 th l2 l3
  | ⟨1, _⟩, ⟨0, _⟩ => exact lc_int_c_ba_10 l2 l3
  | ⟨1, _⟩, ⟨1, _⟩ => exact lc_int_c_ba_11 l2 l3
  | ⟨1, _⟩, ⟨2, _⟩ => exact lc_int_c_ba_12 th l2 l3
  | ⟨2, _⟩, ⟨0, _⟩ => exact lc_int_c_ba_20 l2 l3
  | ⟨2, _⟩, ⟨1, _⟩ => exact lc_int_c_ba_21 l2 l3
  | ⟨2, _⟩, ⟨2, _⟩ => exact lc_int_c_ba_22 th l2 l3

end LateCert.Proofs.SchurSufficientStat
