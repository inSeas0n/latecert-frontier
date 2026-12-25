/-
  Negative Control 03 (MUST FAIL): K=3 simplex overflow `p12 + p13 = 3/5 > 1/2 = mfs`.
  Invokes Tier-2 `checkK3Simplex` directly; kernel refutes `false = true`.
-/
import LateCert

open LateCert.Spec
open LateCert.RatQAlgebra

theorem neg_03_k3_simplex_overflow :
    checkK3Simplex (lcMkRatQ 2 5) (lcMkRatQ 1 5) (lcMkRatQ 1 10) (lcMkRatQ 1 10) (lcMkRatQ 1 2) = true := by
  decide
