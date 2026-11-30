/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Nuclear.Series
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Finite-range approximations and bounded composition of nuclear series.
These are the elementary ideal estimates of Simon, *Trace Ideals and Their
Applications*, second edition, Chapters 2–3. -/

namespace Foundations.NuclearSeries
noncomputable section

variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

def synthesis (p : NuclearSeries E F) (N : ℕ) : (Fin N → ℂ) →ₗ[ℂ] F where
  toFun c := ∑ i, c i • p.vector i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul, Finset.smul_sum]

def analysis (p : NuclearSeries E F) (N : ℕ) : E →ₗ[ℂ] (Fin N → ℂ) :=
  LinearMap.pi (fun i => (p.functional i).toLinearMap)

omit [CompleteSpace F] in
@[simp] theorem synthesis_apply (p : NuclearSeries E F) (N : ℕ) (c : Fin N → ℂ) :
    p.synthesis N c = ∑ i, c i • p.vector i := rfl

omit [CompleteSpace F] in
@[simp] theorem analysis_apply (p : NuclearSeries E F) (N : ℕ) (x : E) (i : Fin N) :
    p.analysis N x i = p.functional i x := rfl

omit [CompleteSpace F] in
theorem factorization (p : NuclearSeries E F) (N : ℕ) :
    (p.synthesis N).comp (p.analysis N) = (p.truncate N).toLinearMap := by
  ext x
  simp only [LinearMap.comp_apply, synthesis_apply, analysis_apply,
    ContinuousLinearMap.coe_coe, truncate, sum_apply,
    term, ContinuousLinearMap.smulRight_apply]
  exact Fin.sum_univ_eq_sum_range (fun n => p.functional n x • p.vector n) N

omit [CompleteSpace F] in
theorem range_truncate_le_span (p : NuclearSeries E F) (N : ℕ) :
    LinearMap.range (p.truncate N).toLinearMap ≤
      Submodule.span ℂ (Set.range (fun i : Fin N => p.vector i)) := by
  rintro y ⟨x, rfl⟩
  rw [← p.factorization N]
  change (∑ i : Fin N, p.functional i x • p.vector i) ∈ _
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, rfl⟩))

omit [CompleteSpace F] in
theorem finiteDimensional_range_truncate (p : NuclearSeries E F) (N : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (p.truncate N).toLinearMap) := by
  letI := FiniteDimensional.span_of_finite ℂ
    (Set.finite_range (fun i : Fin N => p.vector i))
  exact FiniteDimensional.of_injective
    (Submodule.inclusion (p.range_truncate_le_span N)) (Submodule.inclusion_injective _)

def postcompose (p : NuclearSeries E F) (B : F →L[ℂ] G) : NuclearSeries E G where
  functional := p.functional
  vector n := B (p.vector n)
  summable_mass := by
    apply Summable.of_norm_bounded (p.summable_mass.mul_left ‖B‖)
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ ‖p.functional n‖ * (‖B‖ * ‖p.vector n‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring

theorem postcompose_operator (p : NuclearSeries E F) (B : F →L[ℂ] G) :
    (p.postcompose B).operator = B.comp p.operator := by
  ext x
  simp only [operator_apply, postcompose, ContinuousLinearMap.comp_apply]
  rw [B.map_tsum (p.summable_apply x)]
  simp

omit [CompleteSpace F] [CompleteSpace G] in
theorem postcompose_mass_le (p : NuclearSeries E F) (B : F →L[ℂ] G) :
    (p.postcompose B).mass ≤ ‖B‖ * p.mass := by
  rw [mass, mass, ← tsum_mul_left]
  apply Summable.tsum_le_tsum _ (p.postcompose B).summable_mass
    (p.summable_mass.mul_left ‖B‖)
  intro n
  change ‖p.functional n‖ * ‖B (p.vector n)‖ ≤ _
  calc
    _ ≤ ‖p.functional n‖ * (‖B‖ * ‖p.vector n‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

def precompose (p : NuclearSeries E F) (C : D →L[ℂ] E) : NuclearSeries D F where
  functional n := (p.functional n).comp C
  vector := p.vector
  summable_mass := by
    apply Summable.of_norm_bounded (p.summable_mass.mul_right ‖C‖)
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ (‖p.functional n‖ * ‖C‖) * ‖p.vector n‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = _ := by ring

theorem precompose_operator (p : NuclearSeries E F) (C : D →L[ℂ] E) :
    (p.precompose C).operator = p.operator.comp C := by
  ext x
  simp only [operator_apply, precompose, ContinuousLinearMap.comp_apply]

omit [CompleteSpace F] in
theorem precompose_mass_le (p : NuclearSeries E F) (C : D →L[ℂ] E) :
    (p.precompose C).mass ≤ p.mass * ‖C‖ := by
  rw [mass, mass, ← tsum_mul_right]
  apply Summable.tsum_le_tsum _ (p.precompose C).summable_mass
    (p.summable_mass.mul_right ‖C‖)
  intro n
  change ‖(p.functional n).comp C‖ * ‖p.vector n‖ ≤ _
  calc
    _ ≤ (‖p.functional n‖ * ‖C‖) * ‖p.vector n‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring

end
end Foundations.NuclearSeries
