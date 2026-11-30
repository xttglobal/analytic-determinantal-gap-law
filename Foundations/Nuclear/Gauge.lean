/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Nuclear.Approximation

/-! The infimum nuclear gauge on continuous linear maps, its separation
property, quantitative tails and two-sided ideal inequalities. These elementary
presentation estimates are the starting point of Simon, *Trace Ideals and Their
Applications*, second edition, Chapters 2–3; completeness and trace follow in later modules. -/

open scoped Topology
open Filter

namespace Foundations
noncomputable section

variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

def IsNuclear (T : E →L[ℂ] F) : Prop := ∃ p : NuclearSeries E F, p.operator = T

def nuclearGauge (T : E →L[ℂ] F) : ℝ :=
  sInf {a : ℝ | ∃ p : NuclearSeries E F, p.operator = T ∧ p.mass = a}

omit [CompleteSpace F] in
theorem NuclearSeries.isNuclear_operator (p : NuclearSeries E F) : IsNuclear p.operator :=
  ⟨p, rfl⟩

omit [CompleteSpace F] in
theorem presentationMasses_nonempty {T : E →L[ℂ] F} (hT : IsNuclear T) :
    {a : ℝ | ∃ p : NuclearSeries E F, p.operator = T ∧ p.mass = a}.Nonempty := by
  obtain ⟨p, hp⟩ := hT
  exact ⟨p.mass, p, hp, rfl⟩

theorem presentationMasses_bddBelow (T : E →L[ℂ] F) :
    BddBelow {a : ℝ | ∃ p : NuclearSeries E F, p.operator = T ∧ p.mass = a} := by
  refine ⟨0, ?_⟩
  rintro a ⟨p, _, rfl⟩
  exact p.mass_nonneg

theorem nuclearGauge_nonneg {T : E →L[ℂ] F} (hT : IsNuclear T) : 0 ≤ nuclearGauge T := by
  apply le_csInf (presentationMasses_nonempty hT)
  rintro a ⟨p, _, rfl⟩
  exact p.mass_nonneg

theorem norm_le_nuclearGauge {T : E →L[ℂ] F} (hT : IsNuclear T) :
    ‖T‖ ≤ nuclearGauge T := by
  apply le_csInf (presentationMasses_nonempty hT)
  rintro a ⟨p, rfl, rfl⟩
  exact p.norm_operator_le_mass

theorem nuclearGauge_le_mass (p : NuclearSeries E F) : nuclearGauge p.operator ≤ p.mass :=
  csInf_le (presentationMasses_bddBelow _) ⟨p, rfl, rfl⟩

def NuclearSeries.zero : NuclearSeries E F where
  functional _ := 0
  vector _ := 0
  summable_mass := by simp

omit [CompleteSpace F] in
@[simp] theorem NuclearSeries.zero_operator : (NuclearSeries.zero : NuclearSeries E F).operator = 0 := by
  simp [NuclearSeries.operator, NuclearSeries.term, NuclearSeries.zero]

omit [CompleteSpace F] in
@[simp] theorem NuclearSeries.zero_mass : (NuclearSeries.zero : NuclearSeries E F).mass = 0 := by
  simp [NuclearSeries.mass, NuclearSeries.zero]

theorem isNuclear_zero : IsNuclear (0 : E →L[ℂ] F) :=
  ⟨NuclearSeries.zero, NuclearSeries.zero_operator⟩

@[simp] theorem nuclearGauge_zero : nuclearGauge (0 : E →L[ℂ] F) = 0 := by
  apply le_antisymm _ (nuclearGauge_nonneg isNuclear_zero)
  simpa using nuclearGauge_le_mass (NuclearSeries.zero : NuclearSeries E F)

theorem nuclearGauge_eq_zero_iff {T : E →L[ℂ] F} (hT : IsNuclear T) :
    nuclearGauge T = 0 ↔ T = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    exact le_antisymm (h ▸ norm_le_nuclearGauge hT) (norm_nonneg _)
  · rintro rfl
    exact nuclearGauge_zero

theorem NuclearSeries.isNuclear_sub_truncate (p : NuclearSeries E F) (N : ℕ) :
    IsNuclear (p.operator - p.truncate N) := ⟨p.tail N, p.tail_operator N⟩

theorem NuclearSeries.nuclearGauge_sub_truncate_le (p : NuclearSeries E F) (N : ℕ) :
    nuclearGauge (p.operator - p.truncate N) ≤ p.tailMass N := by
  simpa only [p.tail_operator, p.tail_mass] using nuclearGauge_le_mass (p.tail N)

theorem NuclearSeries.nuclearGauge_sub_truncate_tendsto (p : NuclearSeries E F) :
    Tendsto (fun N => nuclearGauge (p.operator - p.truncate N)) atTop (𝓝 0) := by
  exact squeeze_zero (fun N => nuclearGauge_nonneg (p.isNuclear_sub_truncate N))
    p.nuclearGauge_sub_truncate_le p.tailMass_tendsto_zero

theorem IsNuclear.postcompose {T : E →L[ℂ] F} (hT : IsNuclear T) (B : F →L[ℂ] G) :
    IsNuclear (B.comp T) := by
  obtain ⟨p, rfl⟩ := hT
  exact ⟨p.postcompose B, p.postcompose_operator B⟩

theorem IsNuclear.precompose {T : E →L[ℂ] F} (hT : IsNuclear T) (C : D →L[ℂ] E) :
    IsNuclear (T.comp C) := by
  obtain ⟨p, rfl⟩ := hT
  exact ⟨p.precompose C, p.precompose_operator C⟩

/-- The lower-bound characterization of the infimum handles every presentation
simultaneously; division by the positive factor preserves that characterization. -/
theorem nuclearGauge_postcompose_le {T : E →L[ℂ] F} (hT : IsNuclear T)
    (B : F →L[ℂ] G) : nuclearGauge (B.comp T) ≤ ‖B‖ * nuclearGauge T := by
  by_cases hB : B = 0
  · simp [hB]
  have hb : 0 < ‖B‖ := norm_pos_iff.mpr hB
  rw [mul_comm ‖B‖]
  apply (div_le_iff₀ hb).mp
  apply le_csInf (presentationMasses_nonempty hT)
  rintro a ⟨p, rfl, rfl⟩
  apply (div_le_iff₀ hb).mpr
  calc
    nuclearGauge (B.comp p.operator) = nuclearGauge (p.postcompose B).operator := by
      rw [p.postcompose_operator]
    _ ≤ (p.postcompose B).mass := nuclearGauge_le_mass _
    _ ≤ ‖B‖ * p.mass := p.postcompose_mass_le B
    _ = p.mass * ‖B‖ := mul_comm _ _

theorem nuclearGauge_precompose_le {T : E →L[ℂ] F} (hT : IsNuclear T)
    (C : D →L[ℂ] E) : nuclearGauge (T.comp C) ≤ nuclearGauge T * ‖C‖ := by
  by_cases hC : C = 0
  · simp [hC]
  have hc : 0 < ‖C‖ := norm_pos_iff.mpr hC
  apply (div_le_iff₀ hc).mp
  apply le_csInf (presentationMasses_nonempty hT)
  rintro a ⟨p, rfl, rfl⟩
  apply (div_le_iff₀ hc).mpr
  calc
    nuclearGauge (p.operator.comp C) = nuclearGauge (p.precompose C).operator := by
      rw [p.precompose_operator]
    _ ≤ (p.precompose C).mass := nuclearGauge_le_mass _
    _ ≤ p.mass * ‖C‖ := p.precompose_mass_le C

end
end Foundations
