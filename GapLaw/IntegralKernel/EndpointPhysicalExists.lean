/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.EndpointPhysical
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace GapLaw.IntegralKernel.EndpointPhysicalExists
open Foundations Foundations.Fredholm

/-- A real analytic kernel germ at `(a,a)` gives an analytic family of nuclear
operators for the moving intervals, including length zero. -/
theorem physical_operator_family (f : ℝ × ℝ → ℂ) (a : ℝ)
    (hf : AnalyticAt ℝ f (a,a)) :
    ∃ r : NNReal, 0<r ∧ ∃ B : (ℝ × ℝ) → NuclearMap EndpointExistence.H EndpointExistence.H,
      AnalyticAt ℝ B 0 ∧
      (∀ z : ℝ × ℝ, ‖z‖≤(r:ℝ) →
        KernelAssembly.Realizes (μ:=volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun x y => f (a+z.1+z.2*x,a+z.1+z.2*y)) (B z)) ∧
      (∀ κ : ℂ, AnalyticAt ℝ (fun z : ℝ × ℝ =>
        fredholmDet (B z) ((-κ)*(z.2:ℂ))) 0) ∧
      (∀ κ : ℂ, fredholmDet (B 0) ((-κ)*(((0 : ℝ × ℝ).2):ℂ))=1) ∧
      ∀ z : ℝ × ℝ, ‖z‖≤(r:ℝ) → 0≤z.2 →
        ∃ A : NuclearMap
          (Lp ℂ 2 (volume.restrict (Set.Icc (a+z.1) (a+z.1+z.2))))
          (Lp ℂ 2 (volume.restrict (Set.Icc (a+z.1) (a+z.1+z.2)))),
          KernelAssembly.Realizes (μ:=volume.restrict (Set.Icc (a+z.1) (a+z.1+z.2)))
            (fun x y => f (x,y)) A ∧
          ∀ κ : ℂ, fredholmDet A (-κ)=fredholmDet (B z) ((-κ)*(z.2:ℂ)) := by
  obtain ⟨r₀,hr₀,B,hB,hRB,hFD,hzero,heq⟩ := EndpointPhysical.analytic_moving_interval f a hf
  obtain ⟨δ,hδ,hfδ⟩ := hf.exists_ball_analyticOnNhd
  let s : NNReal := ⟨δ/4,by positivity⟩
  let r : NNReal := min r₀ s
  have hs0 : 0<s := by
    change (0:ℝ)<δ/4
    positivity
  have hr0 : 0<r := lt_min hr₀ hs0
  have hrr : r≤r₀ := min_le_left _ _
  have hrδ : (r:ℝ)≤δ/4 := by
    exact_mod_cast (show r≤s from min_le_right _ _)
  refine ⟨r,hr0,B,hB,?_,hFD,hzero,?_⟩
  · intro z hz
    exact hRB z (hz.trans (by exact_mod_cast hrr))
  · intro z hz ht
    have hz₀ : ‖z‖≤(r₀:ℝ) := hz.trans (by exact_mod_cast hrr)
    have hz' : |z.1|≤(r:ℝ) ∧ |z.2|≤(r:ℝ) := by
      simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hz
    have hfa : ∀ w∈Set.Icc (a+z.1) (a+z.1+z.2) ×ˢ
        Set.Icc (a+z.1) (a+z.1+z.2), AnalyticAt ℝ f w := by
      intro w hw
      have hb (x : ℝ) (hx : x∈Set.Icc (a+z.1) (a+z.1+z.2)) :
          |x-a|≤2*(r:ℝ) := by
        apply abs_le.mpr
        constructor <;> nlinarith [hx.1,hx.2,hz'.1,hz'.2,
          le_abs_self z.1,neg_abs_le z.1,le_abs_self z.2]
      apply hfδ w
      change dist w (a,a)<δ
      rw [dist_eq_norm,Prod.norm_def]
      simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
      exact lt_of_le_of_lt (max_le (hb w.1 hw.1) (hb w.2 hw.2)) (by linarith)
    obtain ⟨A,hA,_,_⟩ := KernelMinors.compact_lebesgue_minor_series f
      (Set.Icc (a+z.1) (a+z.1+z.2)) isCompact_Icc hfa
    exact ⟨A,hA,fun κ => heq z hz₀ ht κ A hA⟩

end GapLaw.IntegralKernel.EndpointPhysicalExists
