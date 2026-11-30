/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Nuclear.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.SpecificLimits.Normed

/-! Countable flattening of nuclear presentations
and completeness in the gauge norm. Nonnegative mass summability justifies
product rearrangement; outer tails prove convergence before the wrapper
receives its CompleteSpace instance. -/

open scoped Topology
open Filter
namespace Foundations
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace NuclearSeries

omit [CompleteSpace F] in
theorem summable_product_mass (p : ℕ → NuclearSeries E F)
    (hm : Summable (fun n => (p n).mass)) :
    Summable (fun i : ℕ × ℕ => ‖(p i.1).functional i.2‖ * ‖(p i.1).vector i.2‖) :=
  (summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    ⟨fun n => (p n).summable_mass, hm⟩

def flatten (p : ℕ → NuclearSeries E F) (hm : Summable (fun n => (p n).mass)) :
    NuclearSeries E F where
  functional n := (p (Nat.pairEquiv.symm n).1).functional (Nat.pairEquiv.symm n).2
  vector n := (p (Nat.pairEquiv.symm n).1).vector (Nat.pairEquiv.symm n).2
  summable_mass := (Nat.pairEquiv.symm.summable_iff (f := fun i : ℕ × ℕ =>
    ‖(p i.1).functional i.2‖ * ‖(p i.1).vector i.2‖)).mpr (summable_product_mass p hm)

omit [CompleteSpace F] in
theorem flatten_mass (p : ℕ → NuclearSeries E F) (hm : Summable (fun n => (p n).mass)) :
    (flatten p hm).mass = ∑' n, (p n).mass := by
  change (∑' n, (fun i : ℕ × ℕ => ‖(p i.1).functional i.2‖ * ‖(p i.1).vector i.2‖)
    (Nat.pairEquiv.symm n)) = _
  exact (Nat.pairEquiv.symm.tsum_eq (fun i : ℕ × ℕ =>
    ‖(p i.1).functional i.2‖ * ‖(p i.1).vector i.2‖)).trans
    ((summable_product_mass p hm).tsum_prod' (fun n => (p n).summable_mass))

theorem summable_operators (p : ℕ → NuclearSeries E F)
    (hm : Summable (fun n => (p n).mass)) : Summable (fun n => (p n).operator) :=
  Summable.of_norm_bounded hm (fun n => (p n).norm_operator_le_mass)

theorem summable_product_term (p : ℕ → NuclearSeries E F)
    (hm : Summable (fun n => (p n).mass)) : Summable (fun i : ℕ × ℕ => (p i.1).term i.2) := by
  apply Summable.of_norm
  simpa only [norm_term] using summable_product_mass p hm

theorem flatten_operator (p : ℕ → NuclearSeries E F)
    (hm : Summable (fun n => (p n).mass)) :
    (flatten p hm).operator = ∑' n, (p n).operator := by
  change (∑' n, (fun i : ℕ × ℕ => (p i.1).term i.2) (Nat.pairEquiv.symm n)) = _
  exact (Nat.pairEquiv.symm.tsum_eq (fun i : ℕ × ℕ => (p i.1).term i.2)).trans
    ((summable_product_term p hm).tsum_prod' (fun n => (p n).summable_term))

theorem flatten_tail_operator (p : ℕ → NuclearSeries E F)
    (hm : Summable (fun n => (p n).mass)) (N : ℕ) :
    (flatten (fun n => p (n + N)) ((summable_nat_add_iff N).mpr hm)).operator =
      (flatten p hm).operator - ∑ n ∈ Finset.range N, (p n).operator := by
  rw [flatten_operator, flatten_operator]
  exact eq_sub_of_add_eq' ((summable_operators p hm).sum_add_tsum_nat_add N)

theorem nuclearGauge_flatten_sub_sum_le (p : ℕ → NuclearSeries E F)
    (hm : Summable (fun n => (p n).mass)) (N : ℕ) :
    nuclearGauge ((flatten p hm).operator - ∑ n ∈ Finset.range N, (p n).operator) ≤
      ∑' n, (p (n + N)).mass := by
  rw [← flatten_tail_operator p hm N]
  exact (nuclearGauge_le_mass _).trans_eq (flatten_mass _ _)

omit [CompleteSpace F] in
theorem outer_tail_mass_tendsto_zero (p : ℕ → NuclearSeries E F) :
    Tendsto (fun N => ∑' n, (p (n + N)).mass) atTop (𝓝 0) :=
  tendsto_sum_nat_add (fun n => (p n).mass)

end NuclearSeries

namespace NuclearMap

omit [CompleteSpace F] in
theorem exists_presentation_sequence (u : ℕ → NuclearMap E F) :
    ∃ p : ℕ → NuclearSeries E F, ∀ n,
      (p n).operator = (u n).toContinuousLinearMap ∧ (p n).mass < ‖u n‖ + (1 / 2 : ℝ)^n := by
  apply Classical.axiomOfChoice (r := fun n (p : NuclearSeries E F) =>
    p.operator = (u n).toContinuousLinearMap ∧ p.mass < ‖u n‖ + (1 / 2 : ℝ)^n)
  intro n
  exact exists_presentation_mass_lt (u n).nuclear (by
    change ‖u n‖ < ‖u n‖ + (1 / 2 : ℝ)^n
    exact lt_add_of_pos_right _ (pow_pos (by norm_num) _))

theorem summable_imp_tendsto (u : ℕ → NuclearMap E F) (hu : Summable (fun n => ‖u n‖)) :
    ∃ a, Tendsto (fun N => ∑ n ∈ Finset.range N, u n) atTop (𝓝 a) := by
  obtain ⟨p, hp⟩ := exists_presentation_sequence u
  have hm : Summable (fun n => (p n).mass) := by
    apply Summable.of_nonneg_of_le (fun n => (p n).mass_nonneg)
      (fun n => (hp n).2.le)
    exact hu.add (summable_geometric_of_norm_lt_one (by norm_num))
  let a : NuclearMap E F := ⟨(NuclearSeries.flatten p hm).operator,
    (NuclearSeries.flatten p hm).isNuclear_operator⟩
  refine ⟨a, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hbound (N : ℕ) : ‖(∑ n ∈ Finset.range N, u n) - a‖ ≤ ∑' n, (p (n + N)).mass := by
    rw [norm_sub_rev, norm_eq_nuclearGauge, toContinuousLinearMap_sub, toContinuousLinearMap_sum]
    change nuclearGauge ((NuclearSeries.flatten p hm).operator - _) ≤ _
    simp_rw [← (hp _).1]
    exact NuclearSeries.nuclearGauge_flatten_sub_sum_le p hm N
  exact squeeze_zero (fun _ => norm_nonneg _) hbound (NuclearSeries.outer_tail_mass_tendsto_zero p)

instance : CompleteSpace (NuclearMap E F) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto summable_imp_tendsto

end NuclearMap
end
end Foundations
