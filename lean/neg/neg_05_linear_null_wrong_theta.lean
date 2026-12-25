/-
  Negative Control 05 (MUST FAIL): W3 point `(1/5, 1/5, 1/5)` fails the linear null at `theta0 = 2`.
  Invokes Tier-2 `checkBinaryKitagawaNull` directly; kernel refutes `false = true`.
-/
import LateCert

open ConstellationCore
open ConstellationCore.RatQ
open LateCert.Spec
open LateCert.RatQAlgebra

theorem neg_05_linear_null_wrong_theta :
    checkBinaryKitagawaNull (lcMkRatQ 1 5) (lcMkRatQ 1 5) (lcMkRatQ 1 5) (RatQ.ofInt 2) = true := by
  decide
