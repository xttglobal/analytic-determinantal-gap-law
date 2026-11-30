/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.SmoothExampleMoments

/-! The smooth counterexample on the same open observation windows used by
the interval identifiability theorem. -/
noncomputable section
namespace GapLaw.SmoothExample
open Set MeasureTheory

private theorem thinning_open (w : ℝ → ℝ) {μ : Measure (Configuration domain)}
    (hμ : CountMoments μ (kernel w)) {a b κ : ℝ} (hab : a<b) (hsub : Icc a b ⊆ domain)
    (h₀ : 0≤κ) (h₁ : κ≤1) :
    (emptyAfterThinning μ (Ioo a b) κ : ℂ) = compactDet (kernel w) (Icc a b) κ := by
  have hc := closure_Ioo hab.ne
  rw [thinning_of_moments hμ measurableSet_Ioo (hc ▸ isCompact_Icc) (hc ▸ hsub)
    (summable_masses _ _) h₀ h₁,compactDet_series,compactDet_series]
  simp_rw [minorMass_open_closed]

/-- The single pair of constructed, unequal laws has matching observations
on every sufficiently small *open* right interval at every thinning. -/
theorem same_short_observations {κ : ℝ} (h₀ : 0≤κ) (h₁ : κ≤1) :
    SameObservations (law plus) (law minus) κ := by
  obtain ⟨_,_,hp,hm,_,_,_⟩ := concrete_laws
  intro a ha
  refine ⟨min (1/4) (1-a),lt_min (by norm_num) (sub_pos.mpr ha.2),?_⟩
  intro t ht hsmall
  have hsub : Icc a (a+t) ⊆ domain := fun x hx =>
    ⟨ha.1.trans_le hx.1,by linarith [hx.2,(lt_min_iff.mp hsmall).2]⟩
  refine ⟨hsub,Complex.ofReal_injective ?_⟩
  rw [thinning_open plus hp (lt_add_of_pos_right a ht) hsub h₀ h₁,
    thinning_open minus hm (lt_add_of_pos_right a ht) hsub h₀ h₁]
  exact short_det a t (lt_min_iff.mp hsmall).1.le κ

end GapLaw.SmoothExample
