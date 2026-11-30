/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.TransverseJetAssembly

noncomputable section
open Set MeasureTheory
open scoped Topology
namespace GapLaw

theorem equivalent_iff_all_minors {U : Set ℝ} {K L : Kernel}
    (hU : IsOpen U) (hc : IsPreconnected U) (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L) :
    EquivalentOn U K L ↔ ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, x i ∈ U) → principal K x = principal L x := by
  refine ⟨fun he _ _ hx => he.principal_eq hx,?_⟩
  intro hm
  apply (shortData_iff_equivalent (κ := 1) one_ne_zero hU hc hK hL).mp
  intro a ha
  have selfEq : EquivalentOn U K K := ⟨fun _ => 0,fun _ _ => analyticAt_const,Or.inl (by
    intro z _; simp [gauge,phase])⟩
  obtain ⟨r,hr,he⟩ := selfEq.shortData hU 1 a ha
  refine ⟨r,hr,?_⟩
  intro t ht htr
  have hs := (he t ht htr).1
  refine ⟨hs,tsum_congr fun n => ?_⟩
  congr 1
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  intro x hx
  exact hm n x (fun i => hs (hx i (mem_univ _)))

end GapLaw
