/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.EndpointExistence
import GapLaw.IntegralKernel.AffineFredholm
import Mathlib.Analysis.Analytic.ChangeOrigin
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Topology
namespace GapLaw.IntegralKernel.EndpointPhysical
open Foundations Foundations.Fredholm

lemma fredholmDet_real_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : NuclearMap H H) (r : ℝ) (z : ℂ) :
    fredholmDet (r • A) z=fredholmDet A (z*(r:ℂ)) := by
  rw [← IsScalarTower.algebraMap_smul ℂ r A]
  exact fredholmDet_smul A (algebraMap ℝ ℂ r) z

lemma determinant_analytic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : (ℝ × ℝ) → NuclearMap H H) (hB : AnalyticAt ℝ B 0) (κ : ℂ) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => fredholmDet (B z) ((-κ)*(z.2:ℂ))) 0 := by
  have ht : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) 0 := analyticAt_snd
  have hreal := ht.smul hB
  have hc : AnalyticAt ℝ (fun _ : ℝ × ℝ => -κ) 0 := analyticAt_const
  have hscaled := hc.smul hreal
  have hfd : AnalyticAt ℝ (fun A : NuclearMap H H => fredholmDet A 1) 0 :=
    NuclearAnalytic.fredholmDet_analyticAt_zero.restrictScalars
  have he := hfd.comp_of_eq hscaled (by simp)
  apply he.congr
  apply Filter.Eventually.of_forall
  intro z
  change fredholmDet ((-κ) • (z.2 • B z)) 1=fredholmDet (B z) ((-κ)*(z.2:ℂ))
  rw [fredholmDet_smul,one_mul,fredholmDet_real_smul]

/-- A real analytic kernel germ constructs an analytic collision extension of
its moving-interval Fredholm determinant, for every complex thinning. -/
theorem analytic_moving_interval (f : ℝ × ℝ → ℂ) (a : ℝ)
    (hf : AnalyticAt ℝ f (a,a)) :
    ∃ r : NNReal, 0<r ∧ ∃ B : (ℝ × ℝ) → NuclearMap EndpointExistence.H EndpointExistence.H,
      AnalyticAt ℝ B 0 ∧
      (∀ z : ℝ × ℝ, ‖z‖≤(r:ℝ) →
        KernelAssembly.Realizes (μ:=volume.restrict (Set.Icc (0 : ℝ) 1))
          (fun x y => f (a+z.1+z.2*x,a+z.1+z.2*y)) (B z)) ∧
      (∀ κ : ℂ, AnalyticAt ℝ (fun z : ℝ × ℝ =>
        fredholmDet (B z) ((-κ)*(z.2:ℂ))) 0) ∧
      (∀ κ : ℂ, fredholmDet (B 0) ((-κ)*(((0 : ℝ × ℝ).2):ℂ))=1) ∧
      ∀ z : ℝ × ℝ, ‖z‖≤(r:ℝ) → 0≤z.2 → ∀ κ : ℂ,
        ∀ A : NuclearMap
          (Lp ℂ 2 (volume.restrict (Set.Icc (a+z.1) (a+z.1+z.2))))
          (Lp ℂ 2 (volume.restrict (Set.Icc (a+z.1) (a+z.1+z.2)))),
        KernelAssembly.Realizes (μ:=volume.restrict (Set.Icc (a+z.1) (a+z.1+z.2)))
          (fun x y => f (x,y)) A →
        fredholmDet A (-κ)=fredholmDet (B z) ((-κ)*(z.2:ℂ)) := by
  obtain ⟨r₀,hr₀,B,hB,_,hRB⟩ := EndpointExistence.fixed_interval_family f a hf
  obtain ⟨δ,hδ,hfδ⟩ := hf.exists_ball_analyticOnNhd
  let s : NNReal := ⟨δ/4,by positivity⟩
  let r : NNReal := min r₀ s
  have hs0 : 0<s := by
    change (0 : ℝ)<δ/4
    positivity
  have hr0 : 0<r := lt_min hr₀ hs0
  have hrr : r≤r₀ := min_le_left _ _
  have hrδ : (r:ℝ)≤δ/4 := by
    exact_mod_cast (show r≤s from min_le_right _ _)
  refine ⟨r,hr0,B,hB,?_,determinant_analytic B hB,?_,?_⟩
  · intro z hz
    exact hRB z (hz.trans (by exact_mod_cast hrr))
  · intro κ
    simp
  · intro z hz ht κ A hA
    rcases ht.eq_or_lt with hzero|ht
    · have ht0 : z.2=0 := hzero.symm
      have hμ : volume.restrict (Set.Icc (a+z.1) (a+z.1+z.2))=0 := by
        rw [ht0]
        simp
      letI : Subsingleton (Lp ℂ 2
          (volume.restrict (Set.Icc (a+z.1) (a+z.1+z.2)))) := by
        rw [hμ]
        constructor
        intro u v
        apply Lp.ext
        simp only [MeasureTheory.ae_zero]
        exact Filter.eventually_bot
      calc
        fredholmDet A (-κ)=1 := fredholmDet_zero_hilbert A (-κ)
        _ = _ := by rw [ht0]; simp
    ·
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
      exact AffineFredholm.fredholm_affine f (a+z.1) z.2 ht hfa A hA (B z)
        (hRB z hz₀) (-κ)
end GapLaw.IntegralKernel.EndpointPhysical
