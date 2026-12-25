/-
  Negative Control 04 (MUST FAIL): Continuous K=2 partition violates bin-1 upper bound (`rf1=3/4 > 3/10`).
  Invokes Tier-2 `checkPartitionK2` directly; kernel refutes `false = true`.
-/
import LateCert

open LateCert.Spec
open LateCert.RatQAlgebra

theorem neg_04_partition_k2_outside_bin :
    checkPartitionK2 (lcMkRatQ 0 1) (lcMkRatQ 1 1) (lcMkRatQ 1 1) (lcMkRatQ 2 1)
      (lcMkRatQ 3 4) (lcMkRatQ 1 2) (lcMkRatQ 1 5) (lcMkRatQ 1 2) = true := by
  decide
