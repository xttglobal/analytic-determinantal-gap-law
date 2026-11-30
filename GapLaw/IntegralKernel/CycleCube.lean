/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.CycleApproximation
import GapLaw.IntegralKernel.KernelUniqueness
import Mathlib.MeasureTheory.Integral.Pi
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace GapLaw.IntegralKernel.CycleCube
open Foundations Foundations.HilbertTrace Foundations.Fredholm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- The product along a path through n integration coordinates. -/
def chain (K : α → α → ℂ) : (n : ℕ) → α → α → (Fin n → α) → ℂ
  | 0, x,y,_ => K x y
  | n+1,x,y,z => K x (z 0)*chain K n (z 0) y (Fin.tail z)

omit [IsFiniteMeasure μ] [MeasurableSpace α] in
/-- The recursive path is the finite product of its consecutive edges. -/
lemma chain_eq_prod (K : α → α → ℂ) (n : ℕ) (x y : α) (z : Fin n → α) :
    chain K n x y z=∏ i : Fin (n+1), K (Fin.cons (α:=fun _ => α) x z i) (Fin.snoc (α:=fun _ => α) z y i) := by
  induction n generalizing x y with
  | zero => simp [chain,Fin.snoc_zero]
  | succ n ih =>
    have hz : Fin.snoc (α:=fun _ => α) z y (0 : Fin (n+2))=z 0 :=
      Fin.snoc_apply_zero (α := fun _ : Fin (n+2) => α) (n := n+1) y z
    rw [chain,ih]
    conv_rhs => rw [Fin.prod_univ_succ]
    rw [Fin.cons_zero,hz]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.cons_self_tail,Fin.cons_succ]
    have hs := congrFun (Fin.cons_snoc_eq_snoc_cons (z 0) (Fin.tail z) y) i.succ
    simp only [Fin.cons_succ,Fin.cons_self_tail] at hs
    rw [hs]

omit [IsFiniteMeasure μ] [MeasurableSpace α] in
lemma chain_bound (K : α → α → ℂ) (M : ℝ) (hM : 0≤M)
    (hb : ∀ x y, ‖K x y‖≤M) (n : ℕ) (x y : α) (z : Fin n → α) :
    ‖chain K n x y z‖≤M^(n+1) := by
  induction n generalizing x y with
  | zero => simpa only [chain,Nat.zero_add,pow_one] using hb x y
  | succ n ih =>
    rw [chain,norm_mul]
    apply (mul_le_mul (hb x (z 0)) (ih (z 0) y (Fin.tail z)) (norm_nonneg _) hM).trans_eq
    rw [pow_succ]
    ring

omit [IsFiniteMeasure μ] in
lemma chain_measurable (K : α → α → ℂ)
    (hK : StronglyMeasurable (fun z : α × α => K z.1 z.2)) (n : ℕ) :
    StronglyMeasurable (fun t : (α × α) × (Fin n → α) => chain K n t.1.1 t.1.2 t.2) := by
  induction n with
  | zero => exact hK.comp_measurable measurable_fst
  | succ n ih =>
    have h1 : StronglyMeasurable (fun t : (α × α) × (Fin (n+1) → α) =>
        K t.1.1 (t.2 0)) := by
      have hm : Measurable (fun t : (α × α) × (Fin (n+1) → α) => (t.1.1,t.2 0)) :=
        measurable_fst.fst.prodMk ((measurable_pi_apply (0 : Fin (n+1))).comp measurable_snd)
      exact hK.comp_measurable hm
    have h2 : StronglyMeasurable (fun t : (α × α) × (Fin (n+1) → α) =>
        chain K n (t.2 0) t.1.2 (Fin.tail t.2)) := by
      have hm : Measurable (fun t : (α × α) × (Fin (n+1) → α) =>
          ((t.2 0,t.1.2),Fin.tail t.2)) := by
        apply Measurable.prodMk
        · exact ((measurable_pi_apply 0).comp measurable_snd).prodMk measurable_fst.snd
        · exact measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_snd)
      exact ih.comp_measurable hm
    exact h1.mul h2

lemma chain_integrable (K : α → α → ℂ)
    (hK : StronglyMeasurable (fun z : α × α => K z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ x y, ‖K x y‖≤M) (n : ℕ) (x y : α) :
    Integrable (chain K n x y) (Measure.pi (fun _ : Fin n => μ)) := by
  apply (integrable_const (M^(n+1))).mono'
  · have hm : Measurable (fun z : Fin n → α => ((x,y),z)) :=
      measurable_const.prodMk measurable_id
    exact ((chain_measurable K hK n).comp_measurable hm).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (chain_bound K M hM hb n x y)

set_option backward.isDefEq.respectTransparency false in
/-- Finite-product measure is transported by the standard cons equivalence. -/
lemma integral_cons (n : ℕ) (f : (Fin (n+1) → α) → ℂ) :
    (∫ z : Fin (n+1) → α, f z ∂Measure.pi (fun _ : Fin (n+1) => μ))=
      ∫ t : α × (Fin n → α), f (Fin.cons (α:=fun _ => α) t.1 t.2)
        ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) := by
  rw [←((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).integral_comp']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  apply congrArg f
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth (α:=fun _ => α) 0 t.1 t.2=Fin.cons (α:=fun _ => α) t.1 t.2
  exact Fin.insertNth_zero' t.1 t.2

/-- Bounded Fubini identifies the iterated kernel with its
finite-product integral, including the zero-coordinate case. -/
theorem iterate_eq_cube (K : α → α → ℂ)
    (hK : StronglyMeasurable (fun z : α × α => K z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ x y, ‖K x y‖≤M) (n : ℕ) (x y : α) :
    FiniteCycles.iterate μ K n x y=
      ∫ z : Fin n → α, chain K n x y z ∂Measure.pi (fun _ : Fin n => μ) := by
  induction n generalizing x y with
  | zero => simp [FiniteCycles.iterate,chain,measureReal_def]
  | succ n ih =>
    have hi : Integrable (fun t : α × (Fin n → α) =>
        K x t.1*chain K n t.1 y t.2) (μ.prod (Measure.pi (fun _ : Fin n => μ))) := by
      apply (integrable_const (M^(n+2))).mono'
      · have h1 : StronglyMeasurable (fun t : α × (Fin n → α) => K x t.1) :=
          hK.comp_measurable (measurable_const.prodMk measurable_fst)
        have h2 : StronglyMeasurable (fun t : α × (Fin n → α) => chain K n t.1 y t.2) :=
          (chain_measurable K hK n).comp_measurable
            ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
        exact (h1.mul h2).aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro t
        rw [norm_mul]
        apply (mul_le_mul (hb x t.1) (chain_bound K M hM hb n t.1 y t.2)
          (norm_nonneg _) hM).trans_eq
        rw [pow_succ]
        ring
    have he : (∫ z : Fin (n+1) → α, chain K (n+1) x y z
        ∂Measure.pi (fun _ : Fin (n+1) => μ))=
        ∫ t : α × (Fin n → α), K x t.1*chain K n t.1 y t.2
          ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) := by
      rw [integral_cons]
      simp only [chain,Fin.cons_zero,Fin.tail_cons]
    rw [he,integral_prod _ hi,FiniteCycles.iterate]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    change K x z*FiniteCycles.iterate μ K n z y=
      ∫ w : Fin n → α, K x z*chain K n z y w ∂Measure.pi (fun _ : Fin n => μ)
    rw [ih z y,integral_const_mul]
/-- The cyclic product through n+1 coordinates; the last edge returns
 to the first coordinate. -/
def cycle (K : α → α → ℂ) (n : ℕ) (z : Fin (n+1) → α) : ℂ :=
  chain K n (z 0) (z 0) (Fin.tail z)

omit [IsFiniteMeasure μ] [MeasurableSpace α] in
lemma cycle_eq_prod (K : α → α → ℂ) (n : ℕ) (z : Fin (n+1) → α) :
    cycle K n z=∏ i : Fin (n+1), K (z i) (Fin.snoc (α:=fun _ => α) (Fin.tail z) (z 0) i) := by
  rw [cycle,chain_eq_prod,Fin.cons_self_tail]

lemma cycle_integrable (K : α → α → ℂ)
    (hK : StronglyMeasurable (fun z : α × α => K z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ x y, ‖K x y‖≤M) (n : ℕ) :
    Integrable (cycle K n) (Measure.pi (fun _ : Fin (n+1) => μ)) := by
  apply (integrable_const (M^(n+1))).mono'
  · have hm : Measurable (fun z : Fin (n+1) → α => ((z 0,z 0),Fin.tail z)) := by
      apply Measurable.prodMk
      · exact (measurable_pi_apply 0).prodMk (measurable_pi_apply 0)
      · exact measurable_pi_lambda _ (fun i => measurable_pi_apply i.succ)
    exact ((chain_measurable K hK n).comp_measurable hm).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun z => chain_bound K M hM hb n (z 0) (z 0) (Fin.tail z))

/-- Bounded Fubini converts every iterated cycle integral into its
finite-product cyclic integral, with integrability proved on both sides. -/
theorem cycle_integral_eq_cube (K : α → α → ℂ)
    (hK : StronglyMeasurable (fun z : α × α => K z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ x y, ‖K x y‖≤M) (n : ℕ) :
    (∫ x, FiniteCycles.iterate μ K n x x ∂μ)=
      ∫ z : Fin (n+1) → α, cycle K n z ∂Measure.pi (fun _ : Fin (n+1) => μ) := by
  have hi : Integrable (fun t : α × (Fin n → α) => chain K n t.1 t.1 t.2)
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) := by
    apply (integrable_const (M^(n+1))).mono'
    · exact ((chain_measurable K hK n).comp_measurable
        ((measurable_fst.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => chain_bound K M hM hb n t.1 t.1 t.2)
  have he : (∫ z : Fin (n+1) → α, cycle K n z
      ∂Measure.pi (fun _ : Fin (n+1) => μ))=
      ∫ t : α × (Fin n → α), chain K n t.1 t.1 t.2
        ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) := by
    rw [integral_cons]
    simp only [cycle,Fin.cons_zero,Fin.tail_cons]
  rw [he,integral_prod _ hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => iterate_eq_cube K hK M hM hb n x x)
omit [IsFiniteMeasure μ] [MeasurableSpace α] in
lemma chain_congr_on (K L : α → α → ℂ) (E : Set α)
    (he : ∀ x∈E, ∀ y∈E, K x y=L x y) (n : ℕ)
    (x : α) (hx : x∈E) (y : α) (hy : y∈E) (z : Fin n → α) (hz : ∀ i, z i∈E) :
    chain K n x y z=chain L n x y z := by
  induction n generalizing x y with
  | zero => exact he x hx y hy
  | succ n ih =>
    rw [chain,chain,he x hx (z 0) (hz 0),
      ih (z 0) (hz 0) y hy (Fin.tail z) (fun i => hz i.succ)]

/-- Real analyticity only on the compact rectangle supplies a strongly
measurable globally bounded cut kernel, regardless of values outside that set. -/
lemma analytic_cut_measurable_bounded (f : ℝ × ℝ → ℂ) (I J : Set ℝ)
    (hI : IsCompact I) (hJ : IsCompact J) (hf : ∀ z∈I ×ˢ J, AnalyticAt ℝ f z) :
    StronglyMeasurable (fun z : ℝ × ℝ => PolynomialFeatures.rectangle f I J z.1 z.2) ∧
      ∃ M : ℝ, 0<M ∧ ∀ x y, ‖PolynomialFeatures.rectangle f I J x y‖≤M := by
  classical
  have hc : ContinuousOn f (I ×ˢ J) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have he : (fun z : ℝ × ℝ => PolynomialFeatures.rectangle f I J z.1 z.2)=
      (I ×ˢ J).piecewise f (fun _ => 0) := by
    funext z
    rcases z with ⟨x,y⟩
    by_cases hx : x∈I <;> by_cases hy : y∈J <;>
      simp [PolynomialFeatures.rectangle,Set.piecewise,hx,hy]
  have hm : Measurable ((I ×ˢ J).piecewise f (fun _ => (0:ℂ))) :=
    hc.measurable_piecewise continuous_zero.continuousOn
      (hI.isClosed.measurableSet.prod hJ.isClosed.measurableSet)
  refine ⟨he.symm ▸ hm.stronglyMeasurable,?_⟩
  obtain ⟨M,hM,hbound⟩ := ((hI.prod hJ).image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨M,hM,?_⟩
  intro x y
  by_cases hx : x∈I
  · by_cases hy : y∈J
    · simpa only [PolynomialFeatures.rectangle,Set.indicator_of_mem hx,Set.indicator_of_mem hy]
        using hbound (f (x,y)) (Set.mem_image_of_mem f ⟨hx,hy⟩)
    · simpa [PolynomialFeatures.rectangle,hy] using hM.le
  · simpa [PolynomialFeatures.rectangle,hx] using hM.le

/-- Analytic compact operators have every product-measure trace
cycle, with all integrability and kernel bounds derived from analyticity. -/
theorem compact_cube_cycles (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ × ℝ → ℂ) (I J : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J)
    (hf : ∀ z∈I ×ˢ J, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ),
      KernelAssembly.Realizes (μ:=μ) (PolynomialFeatures.rectangle f I J) A ∧
      ∀ n : ℕ,
        Integrable (cycle (PolynomialFeatures.rectangle f I J) n)
          (Measure.pi (fun _ : Fin (n+1) => μ)) ∧
        trace (positivePower A n)=∫ z : Fin (n+1) → ℝ,
          cycle (PolynomialFeatures.rectangle f I J) n z
            ∂Measure.pi (fun _ : Fin (n+1) => μ) := by
  obtain ⟨A,hA,hcycles⟩ := CycleApproximation.compact_kernel_cycles (μ:=μ) f I J hI hJ hf
  obtain ⟨hm,M,hM,hb⟩ := analytic_cut_measurable_bounded f I J hI hJ hf
  refine ⟨A,hA,?_⟩
  intro n
  exact ⟨cycle_integrable _ hm M hM.le hb n,
    (hcycles n).2.trans (cycle_integral_eq_cube _ hm M hM.le hb n)⟩

/-- Compact restricted Lebesgue product-measure cycles use the original uncut
kernel, with no regularity assumption on its values outside the compact set. -/
theorem restricted_cube_cycles (f : ℝ × ℝ → ℂ) (I : Set ℝ)
    (hI : IsCompact I) (hf : ∀ z∈I ×ˢ I, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 (volume.restrict I)) (Lp ℂ 2 (volume.restrict I)),
      KernelAssembly.Realizes (μ:=volume.restrict I) (fun x y => f (x,y)) A ∧
      ∀ n : ℕ, Integrable (cycle (fun x y => f (x,y)) n)
        (Measure.pi (fun _ : Fin (n+1) => volume.restrict I)) ∧
        trace (positivePower A n)=∫ z : Fin (n+1) → ℝ,
          cycle (fun x y => f (x,y)) n z
            ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict I) := by
  letI : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr hI.measure_lt_top.ne
  obtain ⟨A,hA,hcycles⟩ := compact_cube_cycles (volume.restrict I) f I I hI hI hf
  have hmem : ∀ᵐ x ∂volume.restrict I, x∈I := ae_restrict_mem hI.isClosed.measurableSet
  have he (x : ℝ) (hx : x∈I) (y : ℝ) (hy : y∈I) :
      PolynomialFeatures.rectangle f I I x y=f (x,y) := by
    simp [PolynomialFeatures.rectangle,hx,hy]
  refine ⟨A,KernelUniqueness.congr_on _ _ I hmem he A hA,?_⟩
  intro n
  have hcoords : ∀ᵐ z ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict I), ∀ i, z i∈I :=
    ae_all_iff.mpr (fun i => (Measure.tendsto_eval_ae_ae
      (μ:=fun _ : Fin (n+1) => volume.restrict I) (i:=i)).eventually hmem)
  have hn : cycle (PolynomialFeatures.rectangle f I I) n=ᵐ[
      Measure.pi (fun _ : Fin (n+1) => volume.restrict I)] cycle (fun x y => f (x,y)) n := by
    filter_upwards [hcoords] with z hz
    exact chain_congr_on _ _ I he n (z 0) (hz 0) (z 0) (hz 0) (Fin.tail z) (fun i => hz i.succ)
  exact ⟨(hcycles n).1.congr hn,(hcycles n).2.trans (integral_congr_ae hn)⟩
/-- Every positive trace power is the cyclic product integrated over
the compact Lebesgue cube. -/
theorem compact_lebesgue_product_cycles (f : ℝ × ℝ → ℂ) (I : Set ℝ)
    (hI : IsCompact I) (hf : ∀ z∈I ×ˢ I, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 (volume.restrict I)) (Lp ℂ 2 (volume.restrict I)),
      KernelAssembly.Realizes (μ:=volume.restrict I) (fun x y => f (x,y)) A ∧
      ∀ n : ℕ, Integrable (fun z : Fin (n+1) → ℝ =>
        ∏ i, f (z i,Fin.snoc (α:=fun _ => ℝ) (Fin.tail z) (z 0) i))
          (volume.restrict (Set.univ.pi (fun _ : Fin (n+1) => I))) ∧
        trace (positivePower A n)=∫ z : Fin (n+1) → ℝ in
          Set.univ.pi (fun _ : Fin (n+1) => I),
            ∏ i, f (z i,Fin.snoc (α:=fun _ => ℝ) (Fin.tail z) (z 0) i) := by
  obtain ⟨A,hA,hcycles⟩ := restricted_cube_cycles f I hI hf
  refine ⟨A,hA,?_⟩
  intro n
  have hm : (Measure.pi (fun _ : Fin (n+1) => volume.restrict I))=
      volume.restrict (Set.univ.pi (fun _ : Fin (n+1) => I)) := by
    rw [volume_pi,Measure.restrict_pi_pi]
  have he : cycle (fun x y => f (x,y)) n=(fun z : Fin (n+1) → ℝ =>
      ∏ i, f (z i,Fin.snoc (α:=fun _ => ℝ) (Fin.tail z) (z 0) i)) :=
    funext (cycle_eq_prod (fun x y => f (x,y)) n)
  simpa only [he,hm] using hcycles n
end GapLaw.IntegralKernel.CycleCube
