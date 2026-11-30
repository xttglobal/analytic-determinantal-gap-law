/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.HolomorphicExtension
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace GapLaw

/-- If the derivative is real analytic near a point, so is any real primitive.
Complexification is only used locally, on a disk with a holomorphic primitive. -/
theorem analyticAt_of_analytic_derivative {v f : ℝ → ℝ} {a : ℝ}
    (hv : AnalyticAt ℝ v a) (hder : ∀ᶠ x in 𝓝 a, HasDerivAt f (v x) x) :
    AnalyticAt ℝ f a := by
  have hshift : AnalyticAt ℝ (fun t : ℝ => (v (a+t) : ℂ)) 0 :=
    (Complex.ofRealCLM.analyticAt _).comp (hv.comp_of_eq
      (analyticAt_const.add analyticAt_id) (by simp))
  obtain ⟨V,hV,he⟩ := GapLaw.IntegralKernel.HolomorphicExtension.exists_extension _ hshift
  obtain ⟨r,hr,hVr⟩ := hV.exists_ball_analyticOnNhd
  obtain ⟨P,hP0,hP⟩ := hVr.differentiableOn.isExactOn_ball.with_val_at (0:ℂ) (f a : ℂ)
  have hDiff : DifferentiableOn ℂ P (ball 0 r) := fun z hz => (hP z hz).differentiableAt.differentiableWithinAt
  have hPa := hDiff.analyticOnNhd isOpen_ball 0 (mem_ball_self hr)
  let p := fun t : ℝ => (P (t:ℂ)).re
  have hp : AnalyticAt ℝ p 0 := (Complex.reCLM.analyticAt _).comp
    (hPa.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt _) (by simp))
  have hadd : Tendsto (fun t : ℝ => a+t) (𝓝 0) (𝓝 a) := by
    have hh : Tendsto (fun t : ℝ => a+t) (𝓝 0) (𝓝 (a+(0:ℝ))) := (show Continuous (fun t : ℝ => a+t) by fun_prop).tendsto 0
    simpa only [add_zero] using hh
  have localDer : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt p (v (a+t)) t ∧
      HasDerivAt (fun u : ℝ => f (a+u)) (v (a+t)) t := by
    filter_upwards [he, hadd.eventually hder, ball_mem_nhds (0:ℝ) hr] with t ht hdt htr
    have htC : (t:ℂ) ∈ ball (0:ℂ) r := by simpa [mem_ball,dist_zero_right] using htr
    refine ⟨?_,?_⟩
    · have hh := (hP _ htC).real_of_complex
      simpa [p,ht] using hh
    · simpa [Function.comp_def] using hdt.comp t ((hasDerivAt_id t).const_add a)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp localDer
  have hvEq : EqOn p (fun t : ℝ => f (a+t)) (ball 0 δ) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℝ) δ).isPreconnected
      (fun _ ht => (hball ht).1.differentiableAt.differentiableWithinAt)
      (fun _ ht => (hball ht).2.differentiableAt.differentiableWithinAt)
      (fun _ ht => (hball ht).1.deriv.trans (hball ht).2.deriv.symm)
      (mem_ball_self hδ) (by simp [p,hP0])
  have hf0 := hp.congr (Filter.mem_of_superset (ball_mem_nhds (0:ℝ) hδ) hvEq)
  have hx := hf0.comp_of_eq (analyticAt_id.sub analyticAt_const :
      AnalyticAt ℝ (fun t : ℝ => t-a) a) (by simp)
  simpa [Function.comp_def] using hx

theorem exists_analytic_primitive {U : Set ℝ} (hU : IsOpen U) (hc : U.OrdConnected)
    {v : ℝ → ℝ} (hv : AnalyticOnNhd ℝ v U) :
    ∃ χ : ℝ → ℝ, AnalyticOnNhd ℝ χ U ∧ ∀ x ∈ U, HasDerivAt χ (v x) x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact ⟨0,by simp,by simp⟩
  let χ := fun x : ℝ => ∫ t in a..x, v t
  have hχ (x : ℝ) (hx : x ∈ U) : HasDerivAt χ (v x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hv.continuousOn.mono (hc.uIcc_subset ha hx)).intervalIntegrable
    · exact hv.continuousOn.stronglyMeasurableAtFilter hU x hx
    · exact (hv x hx).continuousAt
  refine ⟨χ,fun x hx => analyticAt_of_analytic_derivative (hv x hx) ?_,hχ⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hχ y hy

end GapLaw
