/-
  LateCert.Spec.WeakIvLinearNull — Pillar 2 Tier-2 Executable Model (Eqs. 3, 7, 12, 15)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
-/
import LateCert.Spec.KitagawaPolyhedron

namespace LateCert.Spec

open ConstellationCore
open ConstellationCore.RatQ

/-- Binary linear null residual `R(theta0)' m = m1 - m0 - theta0 * mfs` (Eq. 7). -/
def evalLinearNullRes (m1 m0 mfs theta0 : RatQ) : RatQ :=
  RatQ.sub (RatQ.sub m1 m0) (RatQ.mul theta0 mfs)

/-- Executable checker for the binary linear null `R(theta0)' m = 0`. -/
def checkLinearNull (m1 m0 mfs theta0 : RatQ) : Bool :=
  RatQ.beqRat (evalLinearNullRes m1 m0 mfs theta0) RatQ.zero

/-- Executable checker for membership in the null-restricted polyhedron `M(theta0)`. -/
def checkBinaryKitagawaNull (m1 m0 mfs theta0 : RatQ) : Bool :=
  checkBinaryKitagawa m1 m0 mfs && checkLinearNull m1 m0 mfs theta0

/-- Exact Wald ratio `(m1 - m0) / mfs` for strictly positive first stage `mfs > 0`. -/
def evalWaldRatio (m1 m0 mfs : RatQ) (hpos : RatQ.lt RatQ.zero mfs) : RatQ :=
  RatQ.divPos (RatQ.sub m1 m0) mfs hpos

/-- Finite `K = 3` linear null residual `R(theta0)' m = evalK3Rf - theta0 * mfs` (Eq. 12). -/
def evalK3LinearNullRes (y1 y2 y3 p12 p13 p02 p03 mfs theta0 : RatQ) : RatQ :=
  RatQ.sub (evalK3Rf y1 y2 y3 p12 p13 p02 p03) (RatQ.mul theta0 mfs)

/-- Continuous `K = 2` partition linear null residual `(rf1_1+rf1_2) - (rf0_1+rf0_2) - theta0*mfs` (Eq. 15). -/
def evalPartitionK2LinearNullRes (rf1_1 rf1_2 rf0_1 rf0_2 mfs theta0 : RatQ) : RatQ :=
  RatQ.sub (RatQ.sub (RatQ.add rf1_1 rf1_2) (RatQ.add rf0_1 rf0_2)) (RatQ.mul theta0 mfs)

end LateCert.Spec
