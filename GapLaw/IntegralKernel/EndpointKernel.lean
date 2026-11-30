/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.EndpointFeatureRealization
import GapLaw.IntegralKernel.KernelSeries
import GapLaw.IntegralKernel.NuclearAnalytic
import Mathlib.Analysis.Analytic.Constructions
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BigOperators
namespace GapLaw.IntegralKernel.EndpointKernel
open Foundations Foundations.Fredholm
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma affine_norm_le (h t : ℝ) (r : NNReal) (hparam : ‖(h,t)‖≤(r:ℝ))
    (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ‖(h+t*x,h+t*y)‖≤2*(r:ℝ) := by
  have hh : |h|≤(r:ℝ) ∧ |t|≤(r:ℝ) := by
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hparam
  have hb (z : ℝ) (hz : |z|≤1) : |h+t*z|≤2*(r:ℝ) := by
    calc
      _ ≤ |h| + |t| * |z| := by simpa only [norm_mul,Real.norm_eq_abs] using norm_add_le h (t*z)
      _ ≤ (r:ℝ)+(r:ℝ)*1 := add_le_add hh.1
        (mul_le_mul hh.2 hz (abs_nonneg _) r.coe_nonneg)
      _ = _ := by ring
  simpa only [Prod.norm_def,Real.norm_eq_abs] using max_le (hb x hx) (hb y hy)

lemma coefficient_bound (S : Set ℝ) (hB : S⊆Set.Icc (-1 : ℝ) 1)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (n : ℕ)
    (h t : ℝ) (r : NNReal) (hparam : ‖(h,t)‖≤(r:ℝ)) (x y : ℝ) :
    ‖PolynomialFeatures.rectangle (fun z => p n (fun _ => (h+t*z.1,h+t*z.2))) S S x y‖≤
      ‖p n‖*(2*(r:ℝ))^n := by
  by_cases hx : x∈S <;> by_cases hy : y∈S
  · simp only [PolynomialFeatures.rectangle,Set.indicator_of_mem hx,
      Set.indicator_of_mem hy]
    have hz := affine_norm_le h t r hparam x y (abs_le.mpr (hB hx)) (abs_le.mpr (hB hy))
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (p n).le_opNorm_mul_prod_of_le (fun _ => hz)
  · simpa [PolynomialFeatures.rectangle,hx,hy] using
      (mul_nonneg (norm_nonneg (p n)) (pow_nonneg (mul_nonneg (by norm_num) r.coe_nonneg) n) :
        0≤‖p n‖*(2*(r:ℝ))^n)
  · simpa [PolynomialFeatures.rectangle,hx,hy] using
      (mul_nonneg (norm_nonneg (p n)) (pow_nonneg (mul_nonneg (by norm_num) r.coe_nonneg) n) :
        0≤‖p n‖*(2*(r:ℝ))^n)
  · simpa [PolynomialFeatures.rectangle,hx,hy] using
      (mul_nonneg (norm_nonneg (p n)) (pow_nonneg (mul_nonneg (by norm_num) r.coe_nonneg) n) :
        0≤‖p n‖*(2*(r:ℝ))^n)

/-- The constructed nuclear Taylor sum realizes the original
analytic kernel after affine endpoint substitution. -/
theorem sum_realizes (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1) (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,a) R) (r : NNReal)
    (hr : ((4*r : NNReal) : ENNReal)<R)
    (h t : ℝ) (hparam : ‖(h,t)‖≤(r:ℝ)) :
    KernelAssembly.Realizes (μ:=μ)
      (PolynomialFeatures.rectangle (fun z => f (a+h+t*z.1,a+h+t*z.2)) S S)
      ((EndpointFeatures.series (μ:=μ) S hS hB p).sum (h,t)) := by
  have hrp := hr.trans_le hp.r_le
  have hr2 : ((2*r : NNReal) : ENNReal)<R :=
    lt_of_le_of_lt (by exact_mod_cast (show 2*r≤4*r by nlinarith [r.coe_nonneg])) hr
  have hAn : Summable (fun n =>
      ‖EndpointFeatures.series (μ:=μ) S hS hB p n (fun _ => (h,t))‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      (EndpointFeatures.summable_norm_mul_pow (μ:=μ) S hS hB p r hrp)
    intro n
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (EndpointFeatures.series (μ:=μ) S hS hB p n).le_opNorm_mul_prod_of_le
        (fun _ => hparam)
  have hMs : Summable (fun n => ‖p n‖*(2*(r:ℝ))^n) := by
    simpa using p.summable_norm_mul_pow (r:=2*r) (hr2.trans_le hp.r_le)
  have hsum := KernelSeries.realizes_tsum (μ:=μ)
    (fun n => PolynomialFeatures.rectangle (fun z => p n (fun _ => (h+t*z.1,h+t*z.2))) S S)
    (fun n => EndpointFeatures.series (μ:=μ) S hS hB p n (fun _ => (h,t)))
    (fun n => EndpointFeatureRealization.coefficient_realizes (μ:=μ) S hS hB p n h t)
    hAn (fun n => ‖p n‖*(2*(r:ℝ))^n)
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)) hMs
    (fun n x y => coefficient_bound S hB p n h t r hparam x y)
  have he : (fun x y => ∑' n,
      PolynomialFeatures.rectangle (fun z => p n (fun _ => (h+t*z.1,h+t*z.2))) S S x y)=
      PolynomialFeatures.rectangle (fun z => f (a+h+t*z.1,a+h+t*z.2)) S S := by
    funext x y
    by_cases hx : x∈S <;> by_cases hy : y∈S
    · simp only [PolynomialFeatures.rectangle,Set.indicator_of_mem hx,
        Set.indicator_of_mem hy]
      have hz := affine_norm_le h t r hparam x y (abs_le.mpr (hB hx)) (abs_le.mpr (hB hy))
      have hball : (h+t*x,h+t*y)∈Metric.eball (0 : ℝ × ℝ) R := by
        rw [Metric.mem_eball,edist_dist,dist_zero_right]
        apply lt_of_le_of_lt _ hr2
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by simpa using hz)
      simpa only [Prod.mk_add_mk,← add_assoc] using (hp.hasSum hball).tsum_eq
    · simp [PolynomialFeatures.rectangle,hy]
    · simp [PolynomialFeatures.rectangle,hx]
    · simp [PolynomialFeatures.rectangle,hx]
  rw [he] at hsum
  exact hsum

/-- Analyticity of the determinant of the explicit endpoint operator
family, with the Jacobian factor and collision value included. The identification
with the moving interval is the change of variables in `AffineFredholm`. -/
theorem determinant_analyticAt_zero (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (r : NNReal) (hr0 : 0<r) (hr : ((4*r : NNReal) : ENNReal)<p.radius) :
    AnalyticAt ℝ (fun z : ℝ × ℝ =>
      fredholmDet ((-z.2) • (EndpointFeatures.series (μ:=μ) S hS hB p).sum z) 1) 0 := by
  have hA := EndpointFeatures.analyticAt_zero (μ:=μ) S hS hB p r hr0 hr
  have ht : AnalyticAt ℝ (fun z : ℝ × ℝ => -z.2) 0 := analyticAt_snd.neg
  have hscaled := ht.smul hA
  have hfd : AnalyticAt ℝ (fun A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) =>
      fredholmDet A 1) ((-((0 : ℝ × ℝ).2)) • (EndpointFeatures.series (μ:=μ) S hS hB p).sum 0) := by
    simpa using (NuclearAnalytic.fredholmDet_analyticAt_zero (H:=Lp ℂ 2 μ)).restrictScalars
  exact hfd.comp (f:=fun z : ℝ × ℝ =>
    (-z.2) • (EndpointFeatures.series (μ:=μ) S hS hB p).sum z) (x:=0) hscaled

end GapLaw.IntegralKernel.EndpointKernel
