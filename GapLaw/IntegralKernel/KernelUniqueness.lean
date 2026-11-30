/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.KernelAssembly
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Topology
namespace GapLaw.IntegralKernel.KernelUniqueness
open Foundations Foundations.HilbertTrace
variable {μ : Measure ℝ}

/-- Integral action alone determines the nuclear map uniquely. -/
theorem unique_of_action (K : ℝ → ℝ → ℂ)
    (A B : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (hA : ∀ u : Lp ℂ 2 μ, ∀ᵐ x ∂μ,
      (A.toContinuousLinearMap u) x=∫ y, K x y*u y ∂μ)
    (hB : ∀ u : Lp ℂ 2 μ, ∀ᵐ x ∂μ,
      (B.toContinuousLinearMap u) x=∫ y, K x y*u y ∂μ) : A=B := by
  apply NuclearMap.ext
  ext1 u
  apply Lp.ext
  filter_upwards [hA u,hB u] with x ha hb
  exact ha.trans hb.symm

/-- Integral realizations of one kernel give the same nuclear map. -/
theorem unique (K : ℝ → ℝ → ℂ)
    (A B : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (hA : KernelAssembly.Realizes K A) (hB : KernelAssembly.Realizes K B) : A=B := by
  exact unique_of_action K A B
    (fun u => (hA.action u).mono (fun _ h => h.2))
    (fun u => (hB.action u).mono (fun _ h => h.2))

/-- Equality on the square of a common full-measure set transports the
integral action and diagonal trace to the new representative. -/
theorem congr_on (K L : ℝ → ℝ → ℂ) (E : Set ℝ)
    (hE : ∀ᵐ x ∂μ, x∈E) (he : ∀ x∈E, ∀ y∈E, K x y=L x y)
    (A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (hA : KernelAssembly.Realizes K A) : KernelAssembly.Realizes L A := by
  have hd : (fun x => K x x)=ᵐ[μ] (fun x => L x x) := by
    filter_upwards [hE] with x hx
    exact he x hx x hx
  refine ⟨?_,hA.diagonal.congr hd,hA.trace_eq.trans (integral_congr_ae hd)⟩
  intro u
  filter_upwards [hE,hA.action u] with x hx hu
  have hr : (fun y => K x y*u y)=ᵐ[μ] (fun y => L x y*u y) := by
    filter_upwards [hE] with y hy
    rw [he x hx y hy]
  exact ⟨hu.1.congr hr,hu.2.trans (integral_congr_ae hr)⟩
end GapLaw.IntegralKernel.KernelUniqueness
