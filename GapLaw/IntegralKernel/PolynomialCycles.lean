/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.KernelLimits
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BigOperators ComplexConjugate
namespace GapLaw.IntegralKernel.PolynomialCycles
open PolynomialFeatures
open Foundations Foundations.HilbertTrace Foundations.Fredholm
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def degreeMass (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (r : NNReal) (n : ℕ) : ℝ :=
  ∑ s : Finset (Fin n), ‖AnalyticSeparation.coefficient (p n) s‖*(r:ℝ)^n

lemma degreeMass_nonneg (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (r : NNReal) (n : ℕ) :
    0≤degreeMass p r n := Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))

lemma degreeMass_summable (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<p.radius) : Summable (degreeMass p r) :=
  AnalyticSeparation.separated_summable p r hr

def degreeKernel (S T : Set ℝ) (a b : ℝ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (n : ℕ) (z : ℝ × ℝ) : ℂ :=
  ∑ s : Finset (Fin n), cutTerm S T a b p ⟨n,s⟩ z

def rawKernel (S T : Set ℝ) (a b : ℝ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (N : ℕ) (x y : ℝ) : ℂ :=
  ∑ n∈Finset.range N, degreeKernel S T a b p n (x,y)

lemma degreeKernel_bound (S T : Set ℝ) (a b : ℝ) (r : NNReal)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (n : ℕ) (z : ℝ × ℝ) :
    ‖degreeKernel S T a b p n z‖≤degreeMass p r n := by
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun s _ => cutTerm_bound S T a b r hBS hBT p ⟨n,s⟩ z)

lemma rawKernel_bound (S T : Set ℝ) (a b : ℝ) (r : NNReal)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (hr : ((2*r : NNReal) : ENNReal)<p.radius) (N : ℕ) (x y : ℝ) :
    ‖rawKernel S T a b p N x y‖≤∑' n, degreeMass p r n := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun n _ => degreeKernel_bound S T a b r hBS hBT p n (x,y))).trans
  exact (degreeMass_summable p r hr).sum_le_tsum _ (fun n _ => degreeMass_nonneg p r n)

lemma monomial_stronglyMeasurable (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) (m : ℕ) :
    StronglyMeasurable (monomial S a m) := by
  have hc : Continuous (fun x : ℝ => ((x-a:ℝ):ℂ)^m) :=
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).pow m
  exact hc.stronglyMeasurable.indicator hS

lemma rawKernel_measurable (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (a b : ℝ) (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (N : ℕ) :
    StronglyMeasurable (fun z : ℝ × ℝ => rawKernel S T a b p N z.1 z.2) := by
  apply Finset.stronglyMeasurable_fun_sum
  intro n _
  apply Finset.stronglyMeasurable_fun_sum
  intro s _
  exact (((monomial_stronglyMeasurable S hS a s.card).comp_measurable measurable_fst).const_mul
    (AnalyticSeparation.coefficient (p n) s)).mul
    ((monomial_stronglyMeasurable T hT b (n-s.card)).comp_measurable measurable_snd)

/-- Whole Taylor degrees converge uniformly as measurable cut kernels. -/
theorem rawKernel_uniform (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (S T : Set ℝ) (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r)) :
    TendstoUniformly (fun N => fun z : ℝ × ℝ => rawKernel S T a b p N z.1 z.2)
      (fun z => rectangle f S T z.1 z.2) atTop := by
  have hrad := lt_of_lt_of_le hr hp.r_le
  have hu := tendstoUniformly_tsum_nat (degreeMass_summable p r hrad)
    (degreeKernel_bound S T a b r hBS hBT p)
  have he : (fun z : ℝ × ℝ => ∑' n, degreeKernel S T a b p n z)=
      (fun z => rectangle f S T z.1 z.2) := by
    funext z
    have hs : Summable (fun i : Index => cutTerm S T a b p i z) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun i => cutTerm_bound S T a b r hBS hBT p i z)
        (coefficient_mass_summable p r hrad))
    calc
      _ = ∑' i : Index, cutTerm S T a b p i z := by
        let g : (Σ n : ℕ, Finset (Fin n)) → ℂ :=
          fun i => cutTerm S T a b p ⟨i.1,i.2⟩ z
        have hg : Summable g := hs
        change (∑' n, ∑ s : Finset (Fin n), g ⟨n,s⟩)=∑' i, g i
        simpa only [tsum_fintype] using hg.tsum_sigma.symm
      _ = _ := cut_series_eq f p a b R hp r hr S T hBS hBT z.1 z.2
  rw [he] at hu
  exact hu

/-- One full-measure set identifies every whole-degree finite kernel with its
polynomial, so finite trace cycles can be transferred to the diagonal. -/
theorem finite_kernel_on_common_set
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (a b : ℝ) (r : NNReal) (hBS : S⊆Set.Icc (a-r) (a+r))
    (hBT : T⊆Set.Icc (b-r) (b+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) :
    ∃ E : Set ℝ, (∀ᵐ x ∂μ, x∈E) ∧ ∀ N x, x∈E → ∀ y, y∈E →
      L2Kernel.finiteKernel
        (fun i : FiniteTruncation.Prefix (fun n => Finset (Fin n)) N =>
          left (μ:=μ) S hS a r hBS p (FiniteTruncation.lift _ i))
        (fun i => right (μ:=μ) T hT b r hBT (FiniteTruncation.lift _ i)) x y=
      rawKernel S T a b p N x y := by
  let E : Set ℝ := {x | (∀ i : Index, left (μ:=μ) S hS a r hBS p i x=
    AnalyticSeparation.coefficient (p i.1) i.2 * monomial S a i.2.card x) ∧
    ∀ i : Index, right (μ:=μ) T hT b r hBT i x=monomial T b (i.1-i.2.card) x}
  have hE : ∀ᵐ x ∂μ, x∈E := by
    filter_upwards [ae_all_iff.mpr (left_ae (μ:=μ) S hS a r hBS p),
      ae_all_iff.mpr (fun i : Index => feature_ae (μ:=μ) T hT b r hBT (i.1-i.2.card))]
      with x hx hy
    exact ⟨hx,hy⟩
  refine ⟨E,hE,?_⟩
  intro N x hx y hy
  unfold L2Kernel.finiteKernel
  have he : ∀ i : FiniteTruncation.Prefix (fun n => Finset (Fin n)) N,
      left (μ:=μ) S hS a r hBS p (FiniteTruncation.lift _ i) x *
        conj (right (μ:=μ) T hT b r hBT (FiniteTruncation.lift _ i) y)=
      cutTerm S T a b p (FiniteTruncation.lift _ i) (x,y) := by
    intro i
    rw [hx.1 _,hy.2 _,monomial_conj]
    rfl
  simp_rw [he]
  change (∑ i : Σ n : Fin N, Finset (Fin n.val), cutTerm S T a b p ⟨i.1.val,i.2⟩ (x,y))=_
  rw [Fintype.sum_sigma]
  exact Fin.sum_univ_eq_sum_range
    (fun n => ∑ s : Finset (Fin n), cutTerm S T a b p ⟨n,s⟩ (x,y)) N

/-- Every positive trace power of the analytic rectangle operator is
its iterated kernel-cycle integral. Analyticity gives all summability
and approximation estimates. -/
theorem higher_cycles (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r)) (n : ℕ) :
    Integrable (fun x => FiniteCycles.iterate μ (rectangle f S T) n x x) μ ∧
      trace (positivePower (operator (μ:=μ) S T hS hT a b r hBS hBT p) n)=
        ∫ x, FiniteCycles.iterate μ (rectangle f S T) n x x ∂μ := by
  classical
  let v := left (μ:=μ) S hS a r hBS p
  let w := right (μ:=μ) T hT b r hBT
  let Aseq := FiniteTruncation.operator (fun n => Finset (Fin n)) v w
  have hmass := feature_mass_summable (μ:=μ) S T hS hT a b r hBS hBT p
    (lt_of_lt_of_le hr hp.r_le)
  have hA : Tendsto Aseq atTop (𝓝 (operator (μ:=μ) S T hS hT a b r hBS hBT p)) :=
    FiniteTruncation.tendsto _ v w hmass
  have hrad := lt_of_lt_of_le hr hp.r_le
  have hlim : ∀ x y, Tendsto (fun N => rawKernel S T a b p N x y) atTop
      (𝓝 (rectangle f S T x y)) := fun x y =>
    (rawKernel_uniform f p a b R hp r hr S T hBS hBT).tendsto_at (x,y)
  obtain ⟨E,hE,hK⟩ := finite_kernel_on_common_set (μ:=μ) S T hS hT a b r hBS hBT p
  apply KernelLimits.trace_cycles_of_approximants Aseq _ hA (rawKernel S T a b p)
    (rectangle f S T) (rawKernel_measurable S T hS hT a b p)
    (∑' n, degreeMass p r n) (tsum_nonneg (degreeMass_nonneg p r))
    (rawKernel_bound S T a b r hBS hBT p hrad) hlim _ n
  intro N k
  have hf := (FiniteCycles.higher_cycle
    (fun i : FiniteTruncation.Prefix (fun n => Finset (Fin n)) N => v (FiniteTruncation.lift _ i))
    (fun i => w (FiniteTruncation.lift _ i)) k).2
  apply hf.trans
  apply integral_congr_ae
  filter_upwards [hE] with x hx
  exact KernelLimits.iterate_congr_on _ _ E hE (hK N) k x hx x hx
end GapLaw.IntegralKernel.PolynomialCycles
