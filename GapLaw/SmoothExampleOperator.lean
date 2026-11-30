/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.SmoothExample
import Mathlib.Analysis.InnerProductSpace.Positive
import GapLaw.IntegralKernel.KernelLinear

noncomputable section
open Set Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace GapLaw.SmoothExample
open GapLaw.IntegralKernel Foundations

/-- Lebesgue measure on the open unit interval. -/
abbrev intervalMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

private theorem unit_mass : intervalMeasure univ = 1 := by
  norm_num [intervalMeasure,Real.volume_Ioo]

private local instance : IsProbabilityMeasure intervalMeasure := ⟨unit_mass⟩

private def feature (w : ℝ → ℝ) : Fin 2 → ℝ → ℂ :=
  ![fun _ => (1/2:ℂ),fun x => (w x:ℂ)/2]

private theorem feature_cont {w : ℝ → ℝ} (hw : Continuous w) (i : Fin 2) :
    Continuous (feature w i) := by
  fin_cases i <;> simp [feature] <;> fun_prop

private theorem feature_bound {w : ℝ → ℝ} (hw : ∀ x, |w x| ≤ 1/2) (i : Fin 2) (x : ℝ) :
    ‖feature w i x‖ ≤ 1/2 := by
  fin_cases i
  · norm_num [feature,norm_div]
  · simp [feature,Real.norm_eq_abs]
    linarith [hw x]

private theorem feature_gram (w : ℝ → ℝ) (x y : ℝ) :
    ∑ i, feature w i x * star (feature w i y) = kernel w (x,y) := by
  simp [Fin.sum_univ_two,feature,kernel]
  rw [show (starRingEnd ℂ) 2 = 2 by exact map_ofNat _ _]
  ring

private theorem finite_positive {μ : Measure ℝ} (v : Fin 2 → Lp ℂ 2 μ) :
    (L2Kernel.finiteOperator v v).toContinuousLinearMap.IsPositive := by
  have he : (L2Kernel.finiteOperator v v).toContinuousLinearMap =
      ∑ i, InnerProductSpace.rankOne ℂ (v i) (v i) := by
    ext u : 1
    rw [L2Kernel.finite_apply]
    simp only [sum_apply,InnerProductSpace.rankOne_apply]
  rw [he]
  exact ContinuousLinearMap.isPositive_sum Finset.univ
    (fun i _ => InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (v i))

private theorem finite_norm_bound {μ : Measure ℝ} (v : Fin 2 → Lp ℂ 2 μ) :
    ‖(L2Kernel.finiteOperator v v).toContinuousLinearMap‖ ≤ ∑ i, ‖v i‖^2 := by
  calc
    _ ≤ ‖L2Kernel.finiteOperator v v‖ := norm_le_nuclearGauge (L2Kernel.finiteOperator v v).nuclear
    _ ≤ ∑ i, ‖L2Kernel.separated (v i) (v i)‖ := norm_sum_le _ _
    _ = _ := by simp only [L2Series.separated_norm,pow_two]

/-- Both smooth kernels act on Lebesgue L² by positive nuclear operators
of norm at most 5/16. The witness realizes the integral action and trace. -/
theorem positive_contraction {w : ℝ → ℝ} (hcont : Continuous w) (hb : ∀ x, |w x| ≤ 1/2) :
    ∃ A : NuclearMap (Lp ℂ 2 intervalMeasure) (Lp ℂ 2 intervalMeasure),
      KernelAssembly.Realizes (μ := intervalMeasure) (fun x y => kernel w (x,y)) A ∧
      A.toContinuousLinearMap.IsPositive ∧ ‖A.toContinuousLinearMap‖ ≤ 5/16 := by
  let hm (i : Fin 2) : MemLp (feature w i) 2 intervalMeasure :=
    MemLp.of_bound (feature_cont hcont i).aestronglyMeasurable _ (ae_of_all _ (feature_bound hb i))
  let v (i : Fin 2) : Lp ℂ 2 intervalMeasure := (hm i).toLp (feature w i)
  have he : ∀ᵐ x ∂intervalMeasure, ∀ i, v i x = feature w i x :=
    ae_all_iff.mpr fun i => MemLp.coeFn_toLp (hm i)
  have hrep := KernelAssembly.realizes_sum
    (fun i x y => v i x * star (v i y)) (fun i => L2Kernel.separated (v i) (v i))
    (fun i => KernelLinear.realizes_separated (v i) (v i))
  refine ⟨L2Kernel.finiteOperator v v,?_,finite_positive v,?_⟩
  · have hd : (fun x => ∑ i, v i x * star (v i x)) =ᵐ[intervalMeasure] fun x => kernel w (x,x) := by
      filter_upwards [he] with x hx
      simpa only [hx] using feature_gram w x x
    refine ⟨?_,hrep.diagonal.congr hd,hrep.trace_eq.trans (integral_congr_ae hd)⟩
    intro u
    filter_upwards [hrep.action u, he] with x hx hxe
    have hxy : (fun y => (∑ i, v i x * star (v i y)) * u y) =ᵐ[intervalMeasure]
        fun y => kernel w (x,y) * u y := by
      filter_upwards [he] with y hye
      simp only [hxe,hye,feature_gram]
    exact ⟨hx.1.congr hxy,hx.2.trans (integral_congr_ae hxy)⟩
  · apply (finite_norm_bound v).trans
    have hun : (measureUnivNNReal intervalMeasure:ℝ) = 1 := by
      simp [measureUnivNNReal]
    have hbound (i : Fin 2) (c : ℝ) (hc : 0 ≤ c) (hh : ∀ x, ‖feature w i x‖ ≤ c) :
        ‖v i‖ ≤ c := by
      have h := Lp.norm_le_of_ae_bound (f := v i) hc (by
        filter_upwards [he] with x hx; rw [hx]; exact hh x)
      simpa [hun] using h
    have h0 := hbound 0 (1/2) (by norm_num) (feature_bound hb 0)
    have h1 := hbound 1 (1/4) (by norm_num) (fun x => by
      simp [feature,Real.norm_eq_abs]; linarith [hb x])
    rw [Fin.sum_univ_two]
    nlinarith [sq_nonneg (‖v 0‖-1/2),sq_nonneg (‖v 1‖-1/4),
      mul_nonneg (sub_nonneg.mpr h0) (show 0 ≤ 1/2+‖v 0‖ by positivity),
      mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1/4+‖v 1‖ by positivity)]

end GapLaw.SmoothExample
