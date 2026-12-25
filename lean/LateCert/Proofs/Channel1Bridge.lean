/-
  LateCert.Proofs.Channel1Bridge — Pillar 5 Formal Proofs (Connectome v10 Pillar 10B, LT10)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 Classical.choice, 0 Quot.sound, axioms <= {propext}).
-/
import LateCert.Spec.Channel1Bridge
import LateCert.Proofs.KitagawaPolyhedron

namespace LateCert.Proofs.Channel1Bridge

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open LateCert.Spec
open LateCert.RatQAlgebra
open LateCert.Proofs.KitagawaPolyhedron

theorem checkChannel1Admissible_sound (ittY1 ittY0 ittX : RatQ) :
    checkChannel1Admissible ittY1 ittY0 ittX = true ↔
    Channel1CohortAdmissible ittY1 ittY0 ittX := by
  unfold checkChannel1Admissible Channel1CohortAdmissible RatQ.bltRat RatQ.bleRat
  constructor
  · intro h
    have h15 := CertComb.bool_and_left h
    have h6 := CertComb.bool_and_right h
    have h14 := CertComb.bool_and_left h15
    have h5 := CertComb.bool_and_right h15
    have h13 := CertComb.bool_and_left h14
    have h4 := CertComb.bool_and_right h14
    have h12 := CertComb.bool_and_left h13
    have h3 := CertComb.bool_and_right h13
    have h1 := CertComb.bool_and_left h12
    have h2 := CertComb.bool_and_right h12
    exact ⟨lcDecideTrueIff.mp h1, lcDecideTrueIff.mp h2, lcDecideTrueIff.mp h3,
           lcDecideTrueIff.mp h4, lcDecideTrueIff.mp h5, lcDecideTrueIff.mp h6⟩
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [lcDecideTrueIff.mpr h1, lcDecideTrueIff.mpr h2, lcDecideTrueIff.mpr h3,
        lcDecideTrueIff.mpr h4, lcDecideTrueIff.mpr h5, lcDecideTrueIff.mpr h6]
    rfl

theorem channel1_admissible_implies_binary_kitagawa {ittY1 ittY0 ittX : RatQ}
    (hAdm : Channel1CohortAdmissible ittY1 ittY0 ittX) :
    InBinaryKitagawa ittY1 ittY0 ittX :=
  ⟨hAdm.2.2.1, hAdm.2.2.2.1, hAdm.2.2.2.2.1, hAdm.2.2.2.2.2, hAdm.2.1⟩

/-- `LT10` (Channel-1 Connectome v10 Pillar 10B): Admissible binary IV/LATE cohort has `LATE in [-1, 1]`. -/
theorem channel1_iv_late_polyhedral_sound {ittY1 ittY0 ittX : RatQ}
    (hAdm : Channel1CohortAdmissible ittY1 ittY0 ittX) :
    LateInInterval (evalWaldRatio ittY1 ittY0 ittX hAdm.1) (RatQ.neg RatQ.one) RatQ.one := by
  have hM := channel1_admissible_implies_binary_kitagawa hAdm
  have hEq : RatQ.eqv (RatQ.sub ittY1 ittY0)
      (RatQ.mul (evalWaldRatio ittY1 ittY0 ittX hAdm.1) ittX) :=
    RatQ.eqv_symm (lcRatQ_divPos_mul_cancel (RatQ.sub ittY1 ittY0) ittX hAdm.1)
  exact thm1_binary_kitagawa_late_bounds hM hAdm.1 hEq

theorem channel1_gate_sound (row : CohortIVRow)
    (h : checkChannel1Gate row = true) :
    Channel1CohortAdmissible row.ittY1 row.ittY0 row.ittX ∧ SmallCellHealthy row.nCellMin := by
  unfold checkChannel1Gate at h
  exact ⟨(checkChannel1Admissible_sound row.ittY1 row.ittY0 row.ittX).mp (CertComb.bool_and_left h),
         (checkSmallCellHealthy_sound row.nCellMin).mp (CertComb.bool_and_right h)⟩

theorem channel1_all_cohorts_sound (rows : List CohortIVRow)
    (h : checkAllChannel1Cohorts rows = true) :
    ∀ row, row ∈ rows →
      Channel1CohortAdmissible row.ittY1 row.ittY0 row.ittX ∧ SmallCellHealthy row.nCellMin := by
  intro row hmem
  exact channel1_gate_sound row (lcCheckAll_mem checkChannel1Gate rows h row hmem)

end LateCert.Proofs.Channel1Bridge
