/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.EndpointKernel
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Topology
namespace GapLaw.IntegralKernel.EndpointExistence
open Foundations Foundations.Fredholm

abbrev H := Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Every real analytic kernel germ at the diagonal constructs an
analytic nuclear family on the fixed unit interval, with the original
kernel action and diagonal trace. The Jacobian-scaled determinant is
analytic at collision. -/
theorem fixed_interval_family (f : ℝ × ℝ → ℂ) (a : ℝ)
    (hf : AnalyticAt ℝ f (a,a)) :
    ∃ r : NNReal, 0<r ∧ ∃ B : (ℝ × ℝ) → NuclearMap H H,
      AnalyticAt ℝ B 0 ∧
      AnalyticAt ℝ (fun z : ℝ × ℝ => fredholmDet ((-z.2) • B z) 1) 0 ∧
      ∀ z : ℝ × ℝ, ‖z‖≤(r:ℝ) →
        KernelAssembly.Realizes (μ:=volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun x y => f (a+z.1+z.2*x,a+z.1+z.2*y)) (B z) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
  rcases hf with ⟨p,R,hp⟩
  obtain ⟨q,hq0,hqR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let r : NNReal := q/4
  have hq : 0<q := by exact_mod_cast hq0
  have hr0 : 0<r := div_pos hq (by norm_num)
  have hfour : 4*r=q := by dsimp [r]; field_simp
  have hr : ((4*r : NNReal) : ENNReal)<R := by rw [hfour]; exact hqR
  have hB : Set.Icc (0 : ℝ) 1⊆Set.Icc (-1 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1],hx.2⟩
  let B : (ℝ × ℝ) → NuclearMap H H :=
    (EndpointFeatures.series (μ:=μ) (Set.Icc 0 1) measurableSet_Icc hB p).sum
  refine ⟨r,hr0,B,?_,?_,?_⟩
  · exact EndpointFeatures.analyticAt_zero (μ:=μ) _ _ hB p r hr0 (hr.trans_le hp.r_le)
  · exact EndpointKernel.determinant_analyticAt_zero (μ:=μ) _ _ hB p r hr0
      (hr.trans_le hp.r_le)
  · intro z hz
    have hsum := EndpointKernel.sum_realizes (μ:=μ) (Set.Icc 0 1)
      measurableSet_Icc hB f p a R hp r hr z.1 z.2 hz
    apply KernelUniqueness.congr_on _ _ (Set.Icc 0 1)
      (ae_restrict_mem measurableSet_Icc) _ _ hsum
    intro x hx y hy
    simp [PolynomialFeatures.rectangle,hx,hy]

end GapLaw.IntegralKernel.EndpointExistence
