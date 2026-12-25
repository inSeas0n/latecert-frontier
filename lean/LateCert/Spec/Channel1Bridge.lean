/-
  LateCert.Spec.Channel1Bridge — Pillar 5 Tier-2 Executable Model (Connectome v10 Pillar 10B)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
-/
import LateCert.Spec.ConstrainedLrAndCi

namespace LateCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb

/-- Read-only Connectome v10 Pillar 10B binary IV/LATE cohort telemetry record. -/
structure CohortIVRow where
  ittY1 : RatQ
  ittY0 : RatQ
  ittX : RatQ
  nCellMin : Nat

/-- Executable Kitagawa admissibility checker for Connectome binary IV/LATE cohorts. -/
def checkChannel1Admissible (ittY1 ittY0 ittX : RatQ) : Bool :=
  RatQ.bltRat RatQ.zero ittX && RatQ.bleRat ittX RatQ.one &&
  RatQ.bleRat RatQ.zero ittY1 && RatQ.bleRat ittY1 ittX &&
  RatQ.bleRat RatQ.zero ittY0 && RatQ.bleRat ittY0 ittX

/-- Combined Channel-1 cohort gate: Kitagawa admissibility AND `n * p >= 30` small-cell floor. -/
def checkChannel1Gate (row : CohortIVRow) : Bool :=
  checkChannel1Admissible row.ittY1 row.ittY0 row.ittX && checkSmallCellHealthy row.nCellMin

/-- Batch Channel-1 cohort validator consuming `ConstellationCore.CertComb.checkAll`. -/
def checkAllChannel1Cohorts (rows : List CohortIVRow) : Bool :=
  CertComb.checkAll checkChannel1Gate rows

end LateCert.Spec
