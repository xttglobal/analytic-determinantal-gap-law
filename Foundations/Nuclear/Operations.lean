/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Nuclear.Gauge
import Mathlib.Logic.Equiv.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Algebra of nuclear presentations and of their
infimum gauge. Interleaving proves addition; vector scaling proves scalar
homogeneity. These are direct Banach-space constructions on presentations;
the Hilbert trace ideals of Simon, Chapters 2–3, are treated in `Foundations.Trace`. -/

namespace Foundations
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace NuclearSeries

def add (p q : NuclearSeries E F) : NuclearSeries E F where
  functional n := Sum.elim p.functional q.functional (Equiv.natSumNatEquivNat.symm n)
  vector n := Sum.elim p.vector q.vector (Equiv.natSumNatEquivNat.symm n)
  summable_mass := by
    let f : ℕ ⊕ ℕ → ℝ := fun i =>
      ‖Sum.elim p.functional q.functional i‖ * ‖Sum.elim p.vector q.vector i‖
    exact (Equiv.natSumNatEquivNat.symm.summable_iff (f := f)).mpr
      (Summable.sum f p.summable_mass q.summable_mass)

omit [CompleteSpace F] in
theorem add_mass (p q : NuclearSeries E F) : (p.add q).mass = p.mass + q.mass := by
  let f : ℕ ⊕ ℕ → ℝ := fun i =>
    ‖Sum.elim p.functional q.functional i‖ * ‖Sum.elim p.vector q.vector i‖
  change (∑' n, f (Equiv.natSumNatEquivNat.symm n)) = _
  rw [Equiv.tsum_eq]
  exact Summable.tsum_sum (f := f) p.summable_mass q.summable_mass

theorem add_operator (p q : NuclearSeries E F) :
    (p.add q).operator = p.operator + q.operator := by
  let f : ℕ ⊕ ℕ → E →L[ℂ] F := fun i =>
    (Sum.elim p.functional q.functional i).smulRight (Sum.elim p.vector q.vector i)
  change (∑' n, f (Equiv.natSumNatEquivNat.symm n)) = _
  rw [Equiv.tsum_eq]
  exact Summable.tsum_sum (f := f) p.summable_term q.summable_term

def smul (a : ℂ) (p : NuclearSeries E F) : NuclearSeries E F where
  functional := p.functional
  vector n := a • p.vector n
  summable_mass := by
    simpa only [norm_smul, ← mul_assoc, mul_comm _ ‖a‖] using p.summable_mass.mul_left ‖a‖

omit [CompleteSpace F] in
theorem smul_mass (a : ℂ) (p : NuclearSeries E F) :
    (p.smul a).mass = ‖a‖ * p.mass := by
  simp only [mass, smul, norm_smul]
  simp_rw [mul_left_comm ‖_‖ ‖a‖]
  exact tsum_mul_left

theorem smul_operator (a : ℂ) (p : NuclearSeries E F) :
    (p.smul a).operator = a • p.operator := by
  ext x
  simp only [operator_apply, smul, smul_apply, smul_comm (p.functional _ x) a]
  exact (p.summable_apply x).tsum_const_smul a

end NuclearSeries

theorem IsNuclear.add {T U : E →L[ℂ] F} (hT : IsNuclear T) (hU : IsNuclear U) :
    IsNuclear (T + U) := by
  obtain ⟨p, rfl⟩ := hT
  obtain ⟨q, rfl⟩ := hU
  exact ⟨p.add q, p.add_operator q⟩

theorem IsNuclear.smul {T : E →L[ℂ] F} (hT : IsNuclear T) (a : ℂ) :
    IsNuclear (a • T) := by
  obtain ⟨p, rfl⟩ := hT
  exact ⟨p.smul a, p.smul_operator a⟩

theorem IsNuclear.neg {T : E →L[ℂ] F} (hT : IsNuclear T) : IsNuclear (-T) := by
  simpa using hT.smul (-1)

theorem IsNuclear.sub {T U : E →L[ℂ] F} (hT : IsNuclear T) (hU : IsNuclear U) :
    IsNuclear (T - U) := by simpa [sub_eq_add_neg] using hT.add hU.neg

omit [CompleteSpace F] in
theorem exists_presentation_mass_lt {T : E →L[ℂ] F} (hT : IsNuclear T)
    {r : ℝ} (hr : nuclearGauge T < r) :
    ∃ p : NuclearSeries E F, p.operator = T ∧ p.mass < r := by
  obtain ⟨a, ⟨p, hp, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (presentationMasses_nonempty hT) hr
  exact ⟨p, hp, ha⟩

theorem nuclearGauge_add_le {T U : E →L[ℂ] F} (hT : IsNuclear T) (hU : IsNuclear U) :
    nuclearGauge (T + U) ≤ nuclearGauge T + nuclearGauge U := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p, hp, hm⟩ := exists_presentation_mass_lt hT (by linarith : nuclearGauge T < nuclearGauge T + ε / 2)
  obtain ⟨q, hq, hn⟩ := exists_presentation_mass_lt hU (by linarith : nuclearGauge U < nuclearGauge U + ε / 2)
  have h := nuclearGauge_le_mass (p.add q)
  rw [p.add_operator, p.add_mass, hp, hq] at h
  linarith

theorem nuclearGauge_smul_le {T : E →L[ℂ] F} (hT : IsNuclear T) (a : ℂ) :
    nuclearGauge (a • T) ≤ ‖a‖ * nuclearGauge T := by
  by_cases ha : a = 0
  · simp [ha]
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [mul_comm ‖a‖]
  apply (div_le_iff₀ hpos).mp
  apply le_csInf (presentationMasses_nonempty hT)
  rintro r ⟨p, rfl, rfl⟩
  apply (div_le_iff₀ hpos).mpr
  simpa [p.smul_operator, p.smul_mass, mul_comm] using nuclearGauge_le_mass (p.smul a)

theorem nuclearGauge_smul {T : E →L[ℂ] F} (hT : IsNuclear T) (a : ℂ) :
    nuclearGauge (a • T) = ‖a‖ * nuclearGauge T := by
  by_cases ha : a = 0
  · simp [ha]
  apply le_antisymm (nuclearGauge_smul_le hT a)
  have h := nuclearGauge_smul_le (hT.smul a) a⁻¹
  rw [inv_smul_smul₀ ha, norm_inv] at h
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  calc
    ‖a‖ * nuclearGauge T ≤ ‖a‖ * (‖a‖⁻¹ * nuclearGauge (a • T)) := mul_le_mul_of_nonneg_left h hp.le
    _ = nuclearGauge (a • T) := by field_simp

theorem nuclearGauge_neg {T : E →L[ℂ] F} (hT : IsNuclear T) :
    nuclearGauge (-T) = nuclearGauge T := by simpa using nuclearGauge_smul hT (-1)

theorem nuclearGauge_sub_le {T U : E →L[ℂ] F} (hT : IsNuclear T) (hU : IsNuclear U) :
    nuclearGauge (T - U) ≤ nuclearGauge T + nuclearGauge U := by
  simpa [sub_eq_add_neg, nuclearGauge_neg hU] using nuclearGauge_add_le hT hU.neg

def nuclearSubmodule : Submodule ℂ (E →L[ℂ] F) where
  carrier := IsNuclear
  zero_mem' := isNuclear_zero
  add_mem' := IsNuclear.add
  smul_mem' a _ h := h.smul a

end
end Foundations
