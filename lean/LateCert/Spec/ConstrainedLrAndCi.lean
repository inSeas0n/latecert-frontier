/-
  LateCert.Spec.ConstrainedLrAndCi — Pillar 4 Tier-2 Executable Model (Eq. 10 & Sec. 2.4-2.5)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
-/
import LateCert.Spec.SchurSufficientStat

namespace LateCert.Spec

open ConstellationCore
open ConstellationCore.RatQ

/-- Constrained Likelihood Ratio statistic `LR(theta0) = Q_null - Q_full` (Eq. 10). -/
def evalLrStat (qNull qFull : RatQ) : RatQ :=
  RatQ.sub qNull qFull

/-- Executable confidence-interval containment test `LR(theta0) <= cv`. -/
def checkInCi (lr cv : RatQ) : Bool :=
  RatQ.bleRat lr cv

/-- Executable feasible CLR rejection rule `LR(theta0) > max(cv, eta)` (Sec. 2.3-2.4). -/
def checkClrReject (lr cv eta : RatQ) : Bool :=
  RatQ.bltRat cv lr && RatQ.bltRat eta lr

/-- Constrained modified-Wald LATE estimator `theta_tilde = (t1 - t0) / tfs` (Eq. 19). -/
def evalConstrainedTheta (t1 t0 tfs : RatQ) (hpos : RatQ.lt RatQ.zero tfs) : RatQ :=
  RatQ.divPos (RatQ.sub t1 t0) tfs hpos

end LateCert.Spec
