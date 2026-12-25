/-
  Negative Control 06 (MUST FAIL): Corrupted Schur weight `lambda2 = 0` yields nonzero covariance on SPD Sigma.
  Invokes Tier-1 `SchurOrthogonal` and Tier-2 `evalSigmaR2`/`evalSigmaTheta1`; kernel refutes `cov12 = 0`.
-/
import LateCert

open ConstellationCore
open ConstellationCore.RatQ
open LateCert.Spec
open LateCert.RatQAlgebra

private def negSym : SymMat3 :=
  ⟨lcMkRatQ 2 1, lcMkRatQ 1 2, lcMkRatQ 1 4, lcMkRatQ 2 1, lcMkRatQ 1 3, lcMkRatQ 3 2⟩

theorem neg_06_schur_wrong_lambda_nonzero_cov :
    let badCov12 := RatQ.sub (evalSigmaR2 negSym RatQ.zero)
      (RatQ.mul RatQ.zero (evalSigmaTheta1 negSym RatQ.zero))
    SchurOrthogonal badCov12 RatQ.zero := by
  unfold SchurOrthogonal
  decide
