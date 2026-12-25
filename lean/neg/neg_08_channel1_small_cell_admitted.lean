/-
  Negative Control 08 (MUST FAIL): Channel-1 cohort with small cell `n = 12 < 30` MUST be rejected.
  Invokes Tier-2 `checkChannel1Gate` directly; kernel refutes `false = true`.
-/
import LateCert

open LateCert.Spec
open LateCert.RatQAlgebra

theorem neg_08_channel1_small_cell_admitted :
    checkChannel1Gate ⟨lcMkRatQ 1 5, lcMkRatQ 1 10, lcMkRatQ 2 5, 12⟩ = true := by
  decide
