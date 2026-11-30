/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Directional.Masses

/-! # Two independent nuclear gauges in the directional bound

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. Each presenting mass can
vary independently. Its infimum belongs to the closure of the nonempty
mass set, and continuity passes the inequality to the two gauges.
No attainment, positive gauge, or division by a gauge is used.
-/
noncomputable section
namespace Foundations.FiniteDeterminant.Directional
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The direction gauge can be minimized with the base presentation still fixed. -/
theorem norm_directional_le_mass_gauge (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A D : H →L[ℂ] H) (p : NuclearSeries H H) (hp : p.operator = A)
    (hD : IsNuclear D) (z : ℂ) :
    ‖compressedDirection S z A D‖ ≤ ‖z‖ * nuclearGauge D * Real.exp (‖z‖ * p.mass) := by
  have hc : IsClosed {d : ℝ | ‖compressedDirection S z A D‖ ≤
      ‖z‖ * d * Real.exp (‖z‖ * p.mass)} := by
    apply isClosed_le continuous_const
    fun_prop
  have hs : {d : ℝ | ∃ q : NuclearSeries H H, q.operator = D ∧ q.mass = d} ⊆
      {d : ℝ | ‖compressedDirection S z A D‖ ≤ ‖z‖ * d * Real.exp (‖z‖ * p.mass)} := by
    rintro d ⟨q, hq, rfl⟩
    exact norm_compressedDirection_le_masses S A D p q hp hq z
  exact closure_minimal hs hc (csInf_mem_closure
    (presentationMasses_nonempty hD) (presentationMasses_bddBelow D))

/-- The sharp directional bound in the two independent nuclear gauges. -/
theorem norm_directional_le_gauges (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A D : H →L[ℂ] H) (hA : IsNuclear A) (hD : IsNuclear D) (z : ℂ) :
    ‖compressedDirection S z A D‖ ≤
      ‖z‖ * nuclearGauge D * Real.exp (‖z‖ * nuclearGauge A) := by
  have hc : IsClosed {a : ℝ | ‖compressedDirection S z A D‖ ≤
      ‖z‖ * nuclearGauge D * Real.exp (‖z‖ * a)} := by
    apply isClosed_le continuous_const
    fun_prop
  have hs : {a : ℝ | ∃ p : NuclearSeries H H, p.operator = A ∧ p.mass = a} ⊆
      {a : ℝ | ‖compressedDirection S z A D‖ ≤
        ‖z‖ * nuclearGauge D * Real.exp (‖z‖ * a)} := by
    rintro a ⟨p, hp, rfl⟩
    exact norm_directional_le_mass_gauge S A D p hp hD z
  exact closure_minimal hs hc (csInf_mem_closure
    (presentationMasses_nonempty hA) (presentationMasses_bddBelow A))

/-- Every finite-rank pair satisfies the gauge bound. -/
theorem norm_directional_finiteRank_le_gauges (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A D : H →L[ℂ] H) (hA : IsFiniteRank A) (hD : IsFiniteRank D) (z : ℂ) :
    ‖compressedDirection S z A D‖ ≤
      ‖z‖ * nuclearGauge D * Real.exp (‖z‖ * nuclearGauge A) :=
  norm_directional_le_gauges S A D (isNuclear_of_finiteRank A hA) (isNuclear_of_finiteRank D hD) z

/-- The gauges are the `NuclearMap` norms. -/
theorem norm_directional_le_nuclearNorm (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A D : NuclearMap H H) (z : ℂ) :
    ‖compressedDirection S z A.toContinuousLinearMap D.toContinuousLinearMap‖ ≤
      ‖z‖ * ‖D‖ * Real.exp (‖z‖ * ‖A‖) :=
  norm_directional_le_gauges S _ _ A.nuclear D.nuclear z

/-- Zero direction gauge gives zero derivative even at a singular base. -/
theorem direction_zero_of_gauge_zero (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A D : H →L[ℂ] H) (hA : IsNuclear A) (hD : IsNuclear D)
    (hzero : nuclearGauge D = 0) (z : ℂ) : compressedDirection S z A D = 0 := by
  have h := norm_directional_le_gauges S A D hA hD z
  simpa [hzero] using h

/-- Zero parameter gives zero derivative without division by either gauge. -/
theorem compressedDirection_at_zero (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A D : H →L[ℂ] H) (hA : IsNuclear A) (hD : IsNuclear D) :
    compressedDirection S 0 A D = 0 := by
  have h := norm_directional_le_gauges S A D hA hD 0
  simpa using h

end Foundations.FiniteDeterminant.Directional
