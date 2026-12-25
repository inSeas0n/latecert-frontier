/-
  LateCert.Spec.SchurSufficientStat — Pillar 3 Tier-2 Executable Model (Lemma 1 & Eq. 11)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
-/
import LateCert.Spec.WeakIvLinearNull

namespace LateCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-- Symmetric `3 x 3` covariance matrix `Sigma` parameterized by its 6 upper-triangular entries. -/
structure SymMat3 where
  s11 : RatQ
  s12 : RatQ
  s13 : RatQ
  s22 : RatQ
  s23 : RatQ
  s33 : RatQ

/-- First entry `(Sigma * R(theta0))_1 = s11 - s12 - theta0 * s13`. -/
def evalSigmaR1 (S : SymMat3) (theta0 : RatQ) : RatQ :=
  RatQ.sub (RatQ.sub S.s11 S.s12) (RatQ.mul theta0 S.s13)

/-- Second entry `(Sigma * R(theta0))_2 = s12 - s22 - theta0 * s23`. -/
def evalSigmaR2 (S : SymMat3) (theta0 : RatQ) : RatQ :=
  RatQ.sub (RatQ.sub S.s12 S.s22) (RatQ.mul theta0 S.s23)

/-- Third entry `(Sigma * R(theta0))_3 = s13 - s23 - theta0 * s33`. -/
def evalSigmaR3 (S : SymMat3) (theta0 : RatQ) : RatQ :=
  RatQ.sub (RatQ.sub S.s13 S.s23) (RatQ.mul theta0 S.s33)

/-- Null-contrast variance `Sigma_{theta0, 1} = R(theta0)' Sigma R(theta0)`. -/
def evalSigmaTheta1 (S : SymMat3) (theta0 : RatQ) : RatQ :=
  RatQ.sub (RatQ.sub (evalSigmaR1 S theta0) (evalSigmaR2 S theta0))
    (RatQ.mul theta0 (evalSigmaR3 S theta0))

/-- Schur regression weight `lambda_2 = Sigma_{theta0, 2} / Sigma_{theta0, 1}`. -/
def evalLambda2 (S : SymMat3) (theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) : RatQ :=
  RatQ.divPos (evalSigmaR2 S theta0) (evalSigmaTheta1 S theta0) hpos

/-- Schur regression weight `lambda_3 = Sigma_{theta0, 3} / Sigma_{theta0, 1}`. -/
def evalLambda3 (S : SymMat3) (theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) : RatQ :=
  RatQ.divPos (evalSigmaR3 S theta0) (evalSigmaTheta1 S theta0) hpos

/-- Exact covariance `Cov(r_1(theta0), r_2(theta0)) = Sigma_{theta0, 2} - lambda_2 * Sigma_{theta0, 1}`. -/
def evalSchurCov12 (S : SymMat3) (theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) : RatQ :=
  RatQ.sub (evalSigmaR2 S theta0)
    (RatQ.mul (evalLambda2 S theta0 hpos) (evalSigmaTheta1 S theta0))

/-- Exact covariance `Cov(r_1(theta0), r_3(theta0)) = Sigma_{theta0, 3} - lambda_3 * Sigma_{theta0, 1}`. -/
def evalSchurCov13 (S : SymMat3) (theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) : RatQ :=
  RatQ.sub (evalSigmaR3 S theta0)
    (RatQ.mul (evalLambda3 S theta0 hpos) (evalSigmaTheta1 S theta0))

/-- Full symmetric bilinear form `u' Sigma v` in `Q^3` for explicit covariance expansion. -/
def evalBilin3 (S : SymMat3) (u1 u2 u3 v1 v2 v3 : RatQ) : RatQ :=
  let sv1 := RatQ.add (RatQ.add (RatQ.mul S.s11 v1) (RatQ.mul S.s12 v2)) (RatQ.mul S.s13 v3)
  let sv2 := RatQ.add (RatQ.add (RatQ.mul S.s12 v1) (RatQ.mul S.s22 v2)) (RatQ.mul S.s23 v3)
  let sv3 := RatQ.add (RatQ.add (RatQ.mul S.s13 v1) (RatQ.mul S.s23 v2)) (RatQ.mul S.s33 v3)
  RatQ.add (RatQ.add (RatQ.mul u1 sv1) (RatQ.mul u2 sv2)) (RatQ.mul u3 sv3)

/-- Linear transform `r = B(theta0) A(theta0) x` separating `r_1` from sufficient statistic `U`. -/
def applyBA3 (theta0 l2 l3 x1 x2 x3 : RatQ) : RatQ × RatQ × RatQ :=
  let r1 := evalLinearNullRes x1 x2 x3 theta0
  let r2 := RatQ.sub x2 (RatQ.mul l2 r1)
  let r3 := RatQ.sub x3 (RatQ.mul l3 r1)
  (r1, r2, r3)

/-- Exact inverse transform `x = C(theta0) r = [B(theta0) A(theta0)]^{-1} r`. -/
def applyC3 (theta0 l2 l3 r1 r2 r3 : RatQ) : RatQ × RatQ × RatQ :=
  let x2 := RatQ.add r2 (RatQ.mul l2 r1)
  let x3 := RatQ.add r3 (RatQ.mul l3 r1)
  let x1 := RatQ.add (RatQ.add r1 x2) (RatQ.mul theta0 x3)
  (x1, x2, x3)

/-- Exact unconstrained Anderson-Rubin statistic `AR(theta0) = (R(theta0)' m)^2 / (R' Sigma R)`. -/
def evalArStat3 (S : SymMat3) (m1 m0 mfs theta0 : RatQ)
    (hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 S theta0)) : RatQ :=
  RatQ.divPos (RatQ.sq (evalLinearNullRes m1 m0 mfs theta0)) (evalSigmaTheta1 S theta0) hpos

/-- Integer `3 x 3` matrix `A(th)` for direct `ConstellationCore.LinAlg.matMul` verification. -/
def lcMatA3Int (th : Int) : Fin 3 → Fin 3 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => -1
  | 0, 2 => -th
  | 1, 1 => 1
  | 2, 2 => 1
  | _, _ => 0

/-- Integer `3 x 3` matrix `B(l2, l3)` for direct `ConstellationCore.LinAlg.matMul` verification. -/
def lcMatB3Int (l2 l3 : Int) : Fin 3 → Fin 3 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 0 => -l2
  | 1, 1 => 1
  | 2, 0 => -l3
  | 2, 2 => 1
  | _, _ => 0

/-- Integer `3 x 3` inverse matrix `C(th, l2, l3) = [B A]^{-1}`. -/
def lcMatC3Int (th l2 l3 : Int) : Fin 3 → Fin 3 → Int := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 + l2 + th * l3
  | 0, 1 => 1
  | 0, 2 => th
  | 1, 0 => l2
  | 1, 1 => 1
  | 2, 0 => l3
  | 2, 2 => 1
  | _, _ => 0

/-- Integer `3 x 3` identity matrix for `ConstellationCore.LinAlg.matMul`. -/
def lcMatI3Int : Fin 3 → Fin 3 → Int := fun i j =>
  if i.val = j.val then 1 else 0

end LateCert.Spec
