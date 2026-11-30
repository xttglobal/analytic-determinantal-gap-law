/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.SmoothExampleSampling
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace GapLaw.SmoothExample

/-- Rational windows suffice to distinguish these locally finite configurations.
This makes their zero-, one- and two-point strata standard Borel images. -/
theorem state_separated : MeasurableSpace.CountablySeparated state := by
  classical
  let W (q : ℚ × ℚ) : Set ℝ := Icc q.1 q.2
  let F (q : ℚ × ℚ) : Set state := if W q ⊆ domain then avoid (W q) else ∅
  have hsep (X Y : state) (h : ∀ q, X ∈ F q ↔ Y ∈ F q) : X.points ⊆ Y.points := by
    intro x hx
    by_contra hxy
    obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (isOpen_Ioo.mem_nhds (X.within_domain hx))
    obtain ⟨l,hal,hl⟩ := exists_rat_btwn ha
    obtain ⟨r,hr,hrb⟩ := exists_rat_btwn hb
    have hW : W (l,r) ⊆ domain := fun y hy => hab ⟨hal.trans_le hy.1,hy.2.trans_lt hrb⟩
    have hY := Y.finite_compact _ hW isCompact_Icc
    have hN : (Y.points ∩ W (l,r))ᶜ ∩ Ioo (l:ℝ) r ∈ 𝓝 x :=
      inter_mem (hY.isClosed.isOpen_compl.mem_nhds (fun hz => hxy hz.1)) (Ioo_mem_nhds hl hr)
    obtain ⟨a',b',⟨ha',hb'⟩,hab'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
    obtain ⟨l',hl'a,hl'x⟩ := exists_rat_btwn ha'
    obtain ⟨r',hr'x,hr'b⟩ := exists_rat_btwn hb'
    have hsmall (y : ℝ) (hy : y ∈ W (l',r')) : y ∈ (Y.points ∩ W (l,r))ᶜ ∩ Ioo (l:ℝ) r :=
      hab' ⟨hl'a.trans_le hy.1,hy.2.trans_lt hr'b⟩
    have hsub : W (l',r') ⊆ domain := fun y hy => hW (Ioo_subset_Icc_self (hsmall y hy).2)
    have heY : Y ∈ F (l',r') := by
      simp only [F,if_pos hsub,avoid,mem_setOf_eq]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hh := hsmall y hy.2
      exact hh.1 ⟨hy.1,Ioo_subset_Icc_self hh.2⟩
    have heX := (h (l',r')).mpr heY
    simp only [F,if_pos hsub,avoid,mem_setOf_eq] at heX
    have hxx : x ∈ X.points ∩ W (l',r') := ⟨hx,hl'x.le,hr'x.le⟩
    simp [heX] at hxx
  refine ⟨⟨Set.range F,Set.countable_range _,?_,?_⟩⟩
  · rintro _ ⟨q,rfl⟩
    by_cases h : W q ⊆ domain
    · simpa [F,h] using measurable_avoid h (isCompact_Icc : IsCompact (W q))
    · simp [F,h]
  · intro X _ Y _ h
    have hq : ∀ q, X ∈ F q ↔ Y ∈ F q := fun q => h _ ⟨q,rfl⟩
    have hh := Set.Subset.antisymm (hsep X Y hq) (hsep Y X fun q => (hq q).symm)
    cases X
    cases Y
    congr


private theorem eq_state {X Y : state} (h : X.points = Y.points) : X = Y := by
  cases X; cases Y; congr

theorem two_swap (p : ℝ × ℝ) : twoConfig p.swap = twoConfig p := by
  apply eq_state
  simp [twoConfig,configuration,Set.pair_comm]

private def ordered : Set (ℝ × ℝ) := {p | p.1 ∈ domain ∧ p.2 ∈ domain ∧ p.1 < p.2}

private theorem measurable_ordered : MeasurableSet ordered :=
  (measurable_fst measurableSet_Ioo).inter ((measurable_snd measurableSet_Ioo).inter
    (measurableSet_lt measurable_fst measurable_snd))

private theorem singleton_embedding :
    MeasurableEmbedding (fun x : domain => oneConfig x.val) := by
  letI := state_separated
  letI := (measurableSet_Ioo : MeasurableSet domain).standardBorel
  apply (measurable_one.comp measurable_subtype_coe).measurableEmbedding
  intro x y h
  have he := congrArg Configuration.points h
  dsimp only [Function.comp_apply] at he
  simp only [oneConfig,configuration,Finset.coe_singleton,inter_eq_left.mpr
    (Set.singleton_subset_iff.mpr x.property),inter_eq_left.mpr
    (Set.singleton_subset_iff.mpr y.property),Set.singleton_eq_singleton_iff] at he
  exact Subtype.ext he

private theorem ordered_embedding :
    MeasurableEmbedding (fun p : ordered => twoConfig p.val) := by
  letI := state_separated
  letI := measurable_ordered.standardBorel
  apply (measurable_two.comp measurable_subtype_coe).measurableEmbedding
  intro p q h
  have he := congrArg Configuration.points h
  dsimp only [Function.comp_apply] at he
  have hsub (a : ordered) : ({a.val.1,a.val.2} : Set ℝ) ⊆ domain := by
    exact Set.pair_subset a.property.1 a.property.2.1
  simp only [twoConfig,configuration,Finset.coe_insert,Finset.coe_singleton,
    inter_eq_left.mpr (hsub p),inter_eq_left.mpr (hsub q),Set.pair_eq_pair_iff] at he
  rcases he with he|he
  · exact Subtype.ext (Prod.ext he.1 he.2)
  · have := p.property.2.2
    have := q.property.2.2
    linarith [he.1,he.2]

theorem ae_generic_pair : ∀ᵐ p ∂pairMeasure,
    p.1 ∈ domain ∧ p.2 ∈ domain ∧ p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae ((measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_eq_fun measurable_fst measurable_snd).compl))).mpr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo,
    intervalMeasure.ae_ne x] with y hy hn
  exact ⟨hx,hy,hn.symm⟩

private theorem stronglyMeasurable_on_image {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {T : X → state} {e : Y → state} {F : state → ℝ}
    (hT : Measurable T) (he : MeasurableEmbedding e) (hF : Measurable (F ∘ e))
    (h : ∀ᵐ x ∂μ, T x ∈ range e) : AEStronglyMeasurable F (μ.map T) := by
  obtain ⟨G,hG,hFG⟩ := he.exists_measurable_extend hF (fun _ => inferInstance)
  apply hG.aestronglyMeasurable.congr
  have ha : ∀ᵐ c ∂μ.map T, c ∈ range e :=
    (ae_map_iff hT.aemeasurable he.measurableSet_range).mpr h
  filter_upwards [ha] with c hc
  obtain ⟨y,rfl⟩ := hc
  exact congrFun hFG y

/-- Tests with measurable pullbacks along single and ordered double configurations
are measurable for each nonempty Janossy component. -/
theorem measurable_under_draws (w : ℝ → ℝ) {F : state → ℝ}
    (h1 : Measurable (fun x : domain => F (oneConfig x.val)))
    (h2 : Measurable (fun p : {p : ℝ × ℝ // p.1 ∈ domain ∧ p.2 ∈ domain ∧ p.1 < p.2}
      => F (twoConfig p.val))) :
    AEStronglyMeasurable F
      ((intervalMeasure.withDensity (fun x => ENNReal.ofReal (oneDensity w x))).map oneConfig) ∧
    AEStronglyMeasurable F
      ((pairMeasure.withDensity (fun p => ENNReal.ofReal (pairDensity w p))).map twoConfig) := by
  constructor
  · apply stronglyMeasurable_on_image measurable_one singleton_embedding h1
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    exact ⟨⟨x,hx⟩,rfl⟩
  · apply stronglyMeasurable_on_image measurable_two ordered_embedding h2
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_generic_pair] with p hp
    rcases lt_or_gt_of_ne hp.2.2 with hlt | hgt
    · exact ⟨⟨p,hp.1,hp.2.1,hlt⟩,rfl⟩
    · exact ⟨⟨p.swap,hp.2.1,hp.1,hgt⟩,two_swap p⟩

end GapLaw.SmoothExample
