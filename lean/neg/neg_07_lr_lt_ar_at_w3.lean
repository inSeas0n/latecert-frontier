/-
  Negative Control 07 (MUST FAIL): Claims constrained LR <= unconstrained AR at W3 (`9/75 <= 2/75` false).
  Invokes Tier-2 `evalEuclidDistSq3` and `evalArStat3` directly; kernel refutes `9/75 <= 2/75`.
-/
import LateCert

open ConstellationCore
open ConstellationCore.RatQ
open LateCert.Spec
open LateCert.RatQAlgebra
open LateCert.Proofs.ConstrainedLrAndCi

theorem neg_07_lr_lt_ar_at_w3 :
    let m := lcMkRatQ 1 5
    let th0 := RatQ.ofInt 2
    let hpos : RatQ.lt RatQ.zero (evalSigmaTheta1 lcIdSymMat3 th0) := by decide
    RatQ.le (evalEuclidDistSq3 m m m RatQ.zero RatQ.zero RatQ.zero)
            (evalArStat3 lcIdSymMat3 m m m th0 hpos) := by
  decide
