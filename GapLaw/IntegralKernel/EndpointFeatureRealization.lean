/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.EndpointFeatures
import GapLaw.IntegralKernel.KernelLinear
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace GapLaw.IntegralKernel.EndpointFeatureRealization
open Foundations
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The fixed nuclear basis realizes the cut real monomials. Both
coordinates and the diagonal use the same full-measure set. -/
theorem basis_realizes (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1) (m l : ℕ) :
    KernelAssembly.Realizes (μ:=μ)
      (fun x y => PolynomialFeatures.monomial S 0 m x*
        PolynomialFeatures.monomial S 0 l y)
      (EndpointFeatures.basis S hS hB m l) := by
  let v : Lp ℂ 2 μ := PolynomialFeatures.feature S hS 0 1 (by simpa using hB) m
  let w : Lp ℂ 2 μ := PolynomialFeatures.feature S hS 0 1 (by simpa using hB) l
  let E : Set ℝ := {x | v x=PolynomialFeatures.monomial S 0 m x ∧
    w x=PolynomialFeatures.monomial S 0 l x}
  have hE : ∀ᵐ x ∂μ, x∈E := by
    filter_upwards [PolynomialFeatures.feature_ae (μ:=μ) S hS 0 1
      (by simpa using hB) m, PolynomialFeatures.feature_ae (μ:=μ) S hS 0 1
      (by simpa using hB) l] with x hx hy
    exact ⟨hx,hy⟩
  apply KernelUniqueness.congr_on (fun x y => v x*star (w y)) _ E hE _ _
    (KernelLinear.realizes_separated v w)
  intro x hx y hy
  rw [hx.1,hy.2]
  exact congrArg (fun z => PolynomialFeatures.monomial S 0 m x*z)
    (PolynomialFeatures.monomial_conj S 0 l y)

/-- Every finite endpoint-series coefficient acts by the corresponding
multilinear Taylor polynomial of the original kernel. -/
theorem coefficient_realizes (S : Set ℝ) (hS : MeasurableSet S)
    (hB : S⊆Set.Icc (-1 : ℝ) 1)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (n : ℕ) (h t : ℝ) :
    KernelAssembly.Realizes (μ:=μ)
      (PolynomialFeatures.rectangle
        (fun z => p n (fun _ => (h+t*z.1,h+t*z.2))) S S)
      (EndpointFeatures.series S hS hB p n (fun _ => (h,t))) := by
  classical
  have hs := KernelAssembly.realizes_sum (μ:=μ)
    (fun V : Finset (Fin n) => fun x y => ∑ U : Finset (Fin n),
      ((t^U.card*h^(n-U.card) : ℝ) : ℂ)*AnalyticSeparation.coefficient (p n) V*
      (PolynomialFeatures.monomial S 0 (V∩U).card x*
        PolynomialFeatures.monomial S 0 (Vᶜ∩U).card y))
    (fun V => ∑ U : Finset (Fin n),
      (((t^U.card*h^(n-U.card) : ℝ) : ℂ)*AnalyticSeparation.coefficient (p n) V) •
        EndpointFeatures.indexedBasis (μ:=μ) S hS hB n V U)
    (fun V => KernelAssembly.realizes_sum (μ:=μ) _ _ (fun U =>
      KernelLinear.realizes_smul _ _ (basis_realizes (μ:=μ) S hS hB _ _) _))
  have hop : (∑ V : Finset (Fin n), ∑ U : Finset (Fin n),
      (((t^U.card*h^(n-U.card) : ℝ) : ℂ)*AnalyticSeparation.coefficient (p n) V) •
        EndpointFeatures.indexedBasis (μ:=μ) S hS hB n V U)=
      EndpointFeatures.series (μ:=μ) S hS hB p n (fun _ => (h,t)) := by
    rw [EndpointFeatures.diagonal]
    apply Finset.sum_congr rfl
    intro V _
    apply Finset.sum_congr rfl
    intro U _
    rw [mul_smul]
    exact IsScalarTower.algebraMap_smul (R:=ℝ) ℂ (t^U.card*h^(n-U.card))
      (AnalyticSeparation.coefficient (p n) V • EndpointFeatures.indexedBasis (μ:=μ) S hS hB n V U)
  rw [hop] at hs
  have he : (fun x y => ∑ V : Finset (Fin n), ∑ U : Finset (Fin n),
      ((t^U.card*h^(n-U.card) : ℝ) : ℂ)*AnalyticSeparation.coefficient (p n) V*
      (PolynomialFeatures.monomial S 0 (V∩U).card x*
        PolynomialFeatures.monomial S 0 (Vᶜ∩U).card y))=
      PolynomialFeatures.rectangle (fun z => p n (fun _ => (h+t*z.1,h+t*z.2))) S S := by
    funext x y
    by_cases hx : x∈S <;> by_cases hy : y∈S
    · simp only [PolynomialFeatures.rectangle,Set.indicator_of_mem hx,
        Set.indicator_of_mem hy,PolynomialFeatures.monomial,sub_zero]
      rw [EndpointExpansion.expansion]
      apply Finset.sum_congr rfl
      intro V _
      apply Finset.sum_congr rfl
      intro U _
      simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
      ring
    · simp [PolynomialFeatures.rectangle,PolynomialFeatures.monomial,hy]
    · simp [PolynomialFeatures.rectangle,PolynomialFeatures.monomial,hx]
    · simp [PolynomialFeatures.rectangle,PolynomialFeatures.monomial,hx]
  rw [he] at hs
  exact hs

end GapLaw.IntegralKernel.EndpointFeatureRealization
