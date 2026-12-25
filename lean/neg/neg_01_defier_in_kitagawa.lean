/-
  Negative Control 01 (MUST FAIL): Defier vector W2 `(2/5, 1/10, 1/5)` is NOT in binary Kitagawa M.
  Invokes Tier-2 `checkBinaryKitagawa` directly; kernel refutes `false = true`.
-/
import LateCert

open LateCert.Spec
open LateCert.RatQAlgebra

theorem neg_01_defier_in_kitagawa :
    checkBinaryKitagawa (lcMkRatQ 2 5) (lcMkRatQ 1 10) (lcMkRatQ 1 5) = true := by
  decide
