/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace GapLaw.IntegralKernel.HolomorphicExtension

def lift (p : FormalMultilinearSeries ℝ ℝ ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ p.coeff

lemma lift_norm_le (p : FormalMultilinearSeries ℝ ℝ ℂ) (n : ℕ) :
    ‖lift p n‖≤‖p n‖ := by
  rw [lift,FormalMultilinearSeries.ofScalars_norm]
  have h := (p n).le_opNorm (fun _ => (1:ℝ))
  simpa only [FormalMultilinearSeries.coeff,Pi.one_def,norm_one,
    Finset.prod_const_one,mul_one] using h

lemma radius_le_lift (p : FormalMultilinearSeries ℝ ℝ ℂ) : p.radius≤(lift p).radius :=
  FormalMultilinearSeries.radius_le_of_le (lift_norm_le p)

lemma lift_diagonal (p : FormalMultilinearSeries ℝ ℝ ℂ) (t : ℝ) (n : ℕ) :
    lift p n (fun _ => (t:ℂ))=p n (fun _ => t) := by
  rw [lift,FormalMultilinearSeries.ofScalars_apply_eq,
    p.apply_eq_prod_smul_coeff]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Complex.real_smul,Complex.ofReal_pow]
  ring

/-- A complex-valued analytic germ of one real variable has a
holomorphic extension, constructed from its multilinear coefficients. -/
theorem exists_extension (f : ℝ → ℂ) (hf : AnalyticAt ℝ f 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      (fun t : ℝ => F (t:ℂ))=ᶠ[𝓝 0] f := by
  obtain ⟨p,hp⟩ := hf
  let q := lift p
  have hq0 : 0<q.radius := lt_of_lt_of_le hp.radius_pos (radius_le_lift p)
  refine ⟨q.sum,(q.hasFPowerSeriesOnBall hq0).analyticAt,?_⟩
  obtain ⟨r,hr⟩ := hp
  filter_upwards [Metric.eball_mem_nhds (0:ℝ) hr.r_pos] with t ht
  have hqt : (t:ℂ)∈Metric.eball (0:ℂ) q.radius := by
    change edist (t:ℂ) (0:ℂ)<q.radius
    rw [← Complex.ofReal_zero,Complex.isometry_ofReal.edist_eq]
    exact lt_of_lt_of_le ht (hr.r_le.trans (radius_le_lift p))
  have hs := (hr.hasSum ht).congr_fun (lift_diagonal p t)
  have he := hs.unique (q.hasSum hqt)
  simpa only [zero_add] using he.symm

end GapLaw.IntegralKernel.HolomorphicExtension
