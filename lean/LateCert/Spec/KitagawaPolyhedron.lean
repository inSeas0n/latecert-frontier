/-
  LateCert.Spec.KitagawaPolyhedron — Pillar 1 Tier-2 Executable Model (Thm. 1 & Sec. 2.2.1-2.2.3)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
-/
import LateCert.Spec.SecuritySpec

namespace LateCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb

/-- Executable checker for the binary Kitagawa polyhedron `M` (Sec. 2.2.1). -/
def checkBinaryKitagawa (m1 m0 mfs : RatQ) : Bool :=
  RatQ.bleRat RatQ.zero m1 && RatQ.bleRat m1 mfs &&
  RatQ.bleRat RatQ.zero m0 && RatQ.bleRat m0 mfs &&
  RatQ.bleRat mfs RatQ.one

/-- Binary reduced-form contrast `mu_RF = mu_RF^1 - mu_RF^0` (Eq. 6). -/
def evalBinaryRf (m1 m0 : RatQ) : RatQ :=
  RatQ.sub m1 m0

/-- Executable checker for the finite `K = 3` outcome simplex polyhedron `M` (Sec. 2.2.2). -/
def checkK3Simplex (p12 p13 p02 p03 mfs : RatQ) : Bool :=
  RatQ.bleRat RatQ.zero p12 && RatQ.bleRat RatQ.zero p13 &&
  RatQ.bleRat (RatQ.add p12 p13) mfs &&
  RatQ.bleRat RatQ.zero p02 && RatQ.bleRat RatQ.zero p03 &&
  RatQ.bleRat (RatQ.add p02 p03) mfs &&
  RatQ.bleRat mfs RatQ.one

/-- Finite `K = 3` reduced-form contrast `(y2-y1)(p12-p02) + (y3-y1)(p13-p03)` (Eq. 12). -/
def evalK3Rf (y1 y2 y3 p12 p13 p02 p03 : RatQ) : RatQ :=
  let d2 := RatQ.sub y2 y1
  let d3 := RatQ.sub y3 y1
  RatQ.sub
    (RatQ.add (RatQ.mul d2 p12) (RatQ.mul d3 p13))
    (RatQ.add (RatQ.mul d2 p02) (RatQ.mul d3 p03))

/-- Executable checker for the two-bin continuous partition constraints (Eqs. 13-14). -/
def checkPartitionK2 (lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs : RatQ) : Bool :=
  let fs1 := RatQ.sub mfs fs2
  RatQ.bleRat lo1 hi1 && RatQ.bleRat hi1 lo2 && RatQ.bleRat lo2 hi2 &&
  RatQ.bleRat RatQ.zero fs2 && RatQ.bleRat fs2 mfs &&
  RatQ.bleRat (RatQ.mul lo1 fs1) rf1 && RatQ.bleRat rf1 (RatQ.mul hi1 fs1) &&
  RatQ.bleRat (RatQ.mul lo2 fs2) rf2 && RatQ.bleRat rf2 (RatQ.mul hi2 fs2)

/-- Aggregated two-bin reduced-form sum `rf1 + rf2`. -/
def evalPartitionK2Rf (rf1 rf2 : RatQ) : RatQ :=
  RatQ.add rf1 rf2

/-- Exact squared Euclidean distance `||a - b||_2^2` in `Q^3` (identity-metric QP objective). -/
def evalEuclidDistSq3 (a1 a2 a3 b1 b2 b3 : RatQ) : RatQ :=
  RatQ.add
    (RatQ.add (RatQ.sq (RatQ.sub a1 b1)) (RatQ.sq (RatQ.sub a2 b2)))
    (RatQ.sq (RatQ.sub a3 b3))

/-- Executable small-cell normal-approximation check `n * p >= 30` (Sec. 2.2.3). -/
def checkSmallCellHealthy (nCell : Nat) : Bool :=
  decide (30 ≤ nCell)

/-- Batch cell health checker over all histogram cells consuming `ConstellationCore.CertComb`. -/
def checkAllCellsHealthy (counts : List Nat) : Bool :=
  CertComb.checkAll checkSmallCellHealthy counts

end LateCert.Spec
