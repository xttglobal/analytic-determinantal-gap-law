/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.KernelUniqueness
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace GapLaw.IntegralKernel.KernelLinear
open Foundations Foundations.HilbertTrace
variable {μ : Measure ℝ}

/-- Complex scalar multiplication preserves integral action and trace. -/
theorem realizes_smul (K : ℝ → ℝ → ℂ)
    (A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (hA : KernelAssembly.Realizes K A) (c : ℂ) :
    KernelAssembly.Realizes (fun x y => c*K x y) (c • A) := by
  constructor
  · intro u
    simp only [NuclearMap.toContinuousLinearMap_smul,ContinuousLinearMap.smul_apply]
    filter_upwards [hA.action u,Lp.coeFn_smul c (A.toContinuousLinearMap u)]
      with x hx hs
    constructor
    · simpa only [mul_assoc] using hx.1.const_mul c
    · simp only [hs,Pi.smul_apply,smul_eq_mul,hx.2,mul_assoc]
      exact (integral_const_mul c _).symm
  · exact hA.diagonal.const_mul c
  · rw [map_smul,smul_eq_mul,hA.trace_eq,integral_const_mul]

/-- Separated L2 features have integral realizations, including the
diagonal and its integrability. -/
theorem realizes_separated (v w : Lp ℂ 2 μ) :
    KernelAssembly.Realizes (fun x y => v x*star (w y))
      (L2Kernel.separated v w) := by
  constructor
  · intro u
    filter_upwards [L2Kernel.separated_integral v w u] with x hx
    exact ⟨L2Kernel.separated_integrable v w u x,hx⟩
  · exact L2Series.diagonal_integrable v w
  · exact L2Kernel.separated_trace v w

end GapLaw.IntegralKernel.KernelLinear
