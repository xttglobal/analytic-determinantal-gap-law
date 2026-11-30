/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.EndpointLift
import GapLaw.IntegralKernel.EndpointExpansion
import GapLaw.IntegralKernel.PolynomialFeatures
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace GapLaw.IntegralKernel.EndpointFeatures
open Foundations
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def basis (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1) (m l : ℕ) :
    NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  L2Kernel.separated
    (PolynomialFeatures.feature S hS 0 1 (by simpa using hB) m)
    (PolynomialFeatures.feature S hS 0 1 (by simpa using hB) l)

lemma norm_basis_le (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1) (m l : ℕ) :
    ‖basis (μ:=μ) S hS hB m l‖≤(PolynomialFeatures.scale μ)^2 := by
  rw [basis,L2Series.separated_norm]
  have hm := PolynomialFeatures.feature_norm (μ:=μ) S hS 0 1
    (by simpa using hB) m
  have hl := PolynomialFeatures.feature_norm (μ:=μ) S hS 0 1
    (by simpa using hB) l
  simp only [NNReal.coe_one,one_pow,mul_one] at hm hl
  simpa only [pow_two] using mul_le_mul hm hl (norm_nonneg _)
    (PolynomialFeatures.scale_nonneg (μ:=μ))

def indexedBasis (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1) (n : ℕ) (V U : Finset (Fin n)) :
    NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  basis S hS hB (V∩U).card (Vᶜ∩U).card

/-- A nuclear-operator formal multilinear series, built from fixed
L2 monomial features. -/
def series (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) :
    FormalMultilinearSeries ℝ (ℝ × ℝ)
      (NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ)) :=
  EndpointLift.lift p (indexedBasis S hS hB)

/-- The original kernel Taylor radius proves nuclear coefficient summability
for the fixed L2 features. -/
theorem summable_norm_mul_pow (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (r : NNReal) (hr : ((4*r : NNReal) : ENNReal)<p.radius) :
    Summable (fun n => ‖series (μ:=μ) S hS hB p n‖*(r:ℝ)^n) := by
  exact EndpointLift.summable_norm_mul_pow p (indexedBasis S hS hB)
    ((PolynomialFeatures.scale μ)^2) (sq_nonneg _)
    (fun n V U => norm_basis_le S hS hB _ _) r hr

/-- A quantitative lower bound for the radius of the nuclear endpoint series. -/
theorem le_radius (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (r : NNReal) (hr : ((4*r : NNReal) : ENNReal)<p.radius) :
    (r : ENNReal)≤(series (μ:=μ) S hS hB p).radius :=
  (series (μ:=μ) S hS hB p).le_radius_of_summable
    (summable_norm_mul_pow S hS hB p r hr)

/-- The diagonal coefficients are finite sums of separated nuclear
operators, including both endpoint variables and degree zero. -/
theorem diagonal (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (n : ℕ) (h t : ℝ) :
    series (μ:=μ) S hS hB p n (fun _ => (h,t))=
      ∑ V : Finset (Fin n), ∑ U : Finset (Fin n),
        (t^U.card*h^(n-U.card)) •
          (AnalyticSeparation.coefficient (p n) V • indexedBasis S hS hB n V U) := by
  simp only [series,EndpointLift.lift,ContinuousMultilinearMap.sum_apply,
    EndpointParameter.monomial_diagonal]

/-- The constructed nuclear series defines a real analytic operator
map at zero whenever the original Taylor radius is positive at the specified
scale. The sum is identified as an integral operator in `EndpointKernel`. -/
theorem analyticAt_zero (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (r : NNReal) (hr0 : 0<r) (hr : ((4*r : NNReal) : ENNReal)<p.radius) :
    AnalyticAt ℝ (series (μ:=μ) S hS hB p).sum 0 := by
  apply FormalMultilinearSeries.hasFPowerSeriesOnBall _ _ |>.analyticAt
  exact lt_of_lt_of_le (by exact_mod_cast hr0) (le_radius S hS hB p r hr)

end GapLaw.IntegralKernel.EndpointFeatures
