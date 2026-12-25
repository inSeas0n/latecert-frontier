/-
  Negative Control 02 (MUST FAIL): LATE value `3/2` violates Theorem 1 binary interval `[-1, 1]`.
  Invokes Tier-1 `LateInInterval` directly; kernel refutes `3/2 <= 1`.
-/
import LateCert

open ConstellationCore
open ConstellationCore.RatQ
open LateCert.Spec
open LateCert.RatQAlgebra

theorem neg_02_late_exceeds_one :
    LateInInterval (lcMkRatQ 3 2) (RatQ.neg RatQ.one) RatQ.one := by
  unfold LateInInterval
  decide
