/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Complex.Basic

/-! Nuclear presentations and their bounded operators. The elementary absolutely
convergent series construction underlies Simon, *Trace Ideals and Their
Applications*, second edition, Chapters 2–3. No trace is defined here. -/

open scoped Topology
open Filter

namespace Foundations

structure NuclearSeries (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  functional : ℕ → E →L[ℂ] ℂ
  vector : ℕ → F
  summable_mass : Summable (fun n => ‖functional n‖ * ‖vector n‖)

namespace NuclearSeries

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def term (p : NuclearSeries E F) (n : ℕ) : E →L[ℂ] F :=
  (p.functional n).smulRight (p.vector n)

noncomputable def mass (p : NuclearSeries E F) : ℝ :=
  ∑' n, ‖p.functional n‖ * ‖p.vector n‖

noncomputable def operator (p : NuclearSeries E F) : E →L[ℂ] F := ∑' n, p.term n

noncomputable def truncate (p : NuclearSeries E F) (N : ℕ) : E →L[ℂ] F :=
  ∑ n ∈ Finset.range N, p.term n

noncomputable def tailMass (p : NuclearSeries E F) (N : ℕ) : ℝ :=
  ∑' n, ‖p.functional (n + N)‖ * ‖p.vector (n + N)‖

omit [CompleteSpace F] in
@[simp] theorem norm_term (p : NuclearSeries E F) (n : ℕ) :
    ‖p.term n‖ = ‖p.functional n‖ * ‖p.vector n‖ :=
  ContinuousLinearMap.norm_smulRight_apply _ _

theorem summable_term (p : NuclearSeries E F) : Summable p.term := by
  apply Summable.of_norm
  simpa only [norm_term] using p.summable_mass

theorem hasSum_term (p : NuclearSeries E F) : HasSum p.term p.operator :=
  p.summable_term.hasSum

theorem summable_apply (p : NuclearSeries E F) (x : E) :
    Summable (fun n => p.functional n x • p.vector n) := by
  exact ((ContinuousLinearMap.apply ℂ F x).hasSum p.hasSum_term).summable

theorem operator_apply (p : NuclearSeries E F) (x : E) :
    p.operator x = ∑' n, p.functional n x • p.vector n := by
  exact ((ContinuousLinearMap.apply ℂ F x).map_tsum p.summable_term)

omit [CompleteSpace F] in
theorem mass_nonneg (p : NuclearSeries E F) : 0 ≤ p.mass :=
  tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem norm_operator_le_mass (p : NuclearSeries E F) : ‖p.operator‖ ≤ p.mass := by
  have h : Summable (fun n => ‖p.term n‖) := by
    simpa only [norm_term] using p.summable_mass
  simpa only [operator, mass, norm_term] using norm_tsum_le_tsum_norm h

theorem truncate_tendsto (p : NuclearSeries E F) :
    Tendsto p.truncate atTop (𝓝 p.operator) := p.hasSum_term.tendsto_sum_nat

def tail (p : NuclearSeries E F) (N : ℕ) : NuclearSeries E F where
  functional n := p.functional (n + N)
  vector n := p.vector (n + N)
  summable_mass := (summable_nat_add_iff N).2 p.summable_mass

omit [CompleteSpace F] in
@[simp] theorem tail_mass (p : NuclearSeries E F) (N : ℕ) :
    (p.tail N).mass = p.tailMass N := rfl

theorem tail_operator (p : NuclearSeries E F) (N : ℕ) :
    (p.tail N).operator = p.operator - p.truncate N := by
  have h := p.summable_term.sum_add_tsum_nat_add N
  change p.truncate N + (p.tail N).operator = p.operator at h
  exact eq_sub_of_add_eq' h

theorem norm_sub_truncate_le_tailMass (p : NuclearSeries E F) (N : ℕ) :
    ‖p.operator - p.truncate N‖ ≤ p.tailMass N := by
  rw [← p.tail_operator N]
  exact (p.tail N).norm_operator_le_mass

omit [CompleteSpace F] in
theorem tailMass_tendsto_zero (p : NuclearSeries E F) :
    Tendsto p.tailMass atTop (𝓝 0) := by
  exact tendsto_sum_nat_add (fun n => ‖p.functional n‖ * ‖p.vector n‖)

end
end NuclearSeries
end Foundations
