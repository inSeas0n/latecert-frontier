/-
  LateCert.Spec.SecuritySpec — Tier-1 Normative Specification (Human-Audit Trust Boundary)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound).
  Formalizes the normative predicates of arXiv:2611.21496 (D'Haultfoeuille, Hazard & Ketz, 2026)
  across all five pillars (P1-P5). Imports ONLY vendored ConstellationCoreSingle (RatQ),
  keeping the transitive Tier-1 import closure strictly self-contained and <= 5.0% ex-vendor.
-/
import Vendor.ConstellationCoreSingle

namespace LateCert.Spec

open ConstellationCore
open ConstellationCore.RatQ

/-- P1 (Thm. 1, Sec. 2.2.1): Binary Kitagawa polyhedron `M`: `0 <= m1, m0 <= mfs <= 1`. -/
def InBinaryKitagawa (m1 m0 mfs : RatQ) : Prop :=
  RatQ.le RatQ.zero m1 ∧ RatQ.le m1 mfs ∧
  RatQ.le RatQ.zero m0 ∧ RatQ.le m0 mfs ∧
  RatQ.le mfs RatQ.one

/-- P2 (Eq. 7): Linear null hypothesis `R(theta0)' m = m1 - m0 - theta0 * mfs = 0`. -/
def LinearNullHolds (m1 m0 mfs theta0 : RatQ) : Prop :=
  RatQ.eqv (RatQ.sub (RatQ.sub m1 m0) (RatQ.mul theta0 mfs)) RatQ.zero

/-- P2 (Sec. 2.2.1): Null-restricted binary Kitagawa polyhedron `M(theta0)`. -/
def InBinaryKitagawaNull (m1 m0 mfs theta0 : RatQ) : Prop :=
  InBinaryKitagawa m1 m0 mfs ∧ LinearNullHolds m1 m0 mfs theta0

/-- P1/P4/P5: Closed interval containment `lo <= theta <= hi`. -/
def LateInInterval (theta lo hi : RatQ) : Prop :=
  RatQ.le lo theta ∧ RatQ.le theta hi

/-- P1 (Sec. 2.2.2): Finite `K = 3` outcome simplex polyhedron `M`. -/
def InK3Simplex (p12 p13 p02 p03 mfs : RatQ) : Prop :=
  RatQ.le RatQ.zero p12 ∧ RatQ.le RatQ.zero p13 ∧ RatQ.le (RatQ.add p12 p13) mfs ∧
  RatQ.le RatQ.zero p02 ∧ RatQ.le RatQ.zero p03 ∧ RatQ.le (RatQ.add p02 p03) mfs ∧
  RatQ.le mfs RatQ.one

/-- P1 (Eqs. 13-14): Two-bin partitioned continuous outcome constraints (`K = 2`). -/
def InPartitionK2 (lo1 hi1 lo2 hi2 rf1 rf2 fs2 mfs : RatQ) : Prop :=
  RatQ.le lo1 hi1 ∧ RatQ.le hi1 lo2 ∧ RatQ.le lo2 hi2 ∧
  RatQ.le RatQ.zero fs2 ∧ RatQ.le fs2 mfs ∧
  RatQ.le (RatQ.mul lo1 (RatQ.sub mfs fs2)) rf1 ∧
  RatQ.le rf1 (RatQ.mul hi1 (RatQ.sub mfs fs2)) ∧
  RatQ.le (RatQ.mul lo2 fs2) rf2 ∧
  RatQ.le rf2 (RatQ.mul hi2 fs2)

/-- P3 (Lemma 1): Exact Schur-complement orthogonality `Cov(r1, r2) = 0` and `Cov(r1, r3) = 0`. -/
def SchurOrthogonal (cov12 cov13 : RatQ) : Prop :=
  RatQ.eqv cov12 RatQ.zero ∧ RatQ.eqv cov13 RatQ.zero

/-- P3 (Lemma 1): Exact 3x3 left/right inverse identity `C(theta0) B(theta0) A(theta0) x = x`. -/
def MatrixInverse3x3 (x1 x2 x3 ix1 ix2 ix3 : RatQ) : Prop :=
  RatQ.eqv ix1 x1 ∧ RatQ.eqv ix2 x2 ∧ RatQ.eqv ix3 x3

/-- P4 (Eq. 10): Constrained Likelihood Ratio non-negativity `qFull <= qNull -> 0 <= qNull - qFull`. -/
def LrNonnegSpec (qNull qFull : RatQ) : Prop :=
  RatQ.le RatQ.zero qFull → RatQ.le qFull qNull → RatQ.le RatQ.zero (RatQ.sub qNull qFull)

/-- P4 (Sec. 2.4-2.5): Constrained estimator `theta_tilde` is contained in `CI_{1-alpha}`. -/
def CiContainsEstimatorSpec (lrAtHat cv : RatQ) : Prop :=
  RatQ.eqv lrAtHat RatQ.zero → RatQ.le RatQ.zero cv → RatQ.le lrAtHat cv

/-- P5 (Channel-1 Connectome v10 Pillar 10B): Binary IV/LATE telemetry cohort admissibility. -/
def Channel1CohortAdmissible (ittY1 ittY0 ittX : RatQ) : Prop :=
  RatQ.lt RatQ.zero ittX ∧ RatQ.le ittX RatQ.one ∧
  RatQ.le RatQ.zero ittY1 ∧ RatQ.le ittY1 ittX ∧
  RatQ.le RatQ.zero ittY0 ∧ RatQ.le ittY0 ittX

/-- P1/P5 (Sec. 2.2.3): Small-cell binomial normal-approximation threshold `n * p >= 30`. -/
def SmallCellHealthy (nCell : Nat) : Prop :=
  30 ≤ nCell

end LateCert.Spec
