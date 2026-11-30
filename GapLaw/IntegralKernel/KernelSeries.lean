/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.KernelLinear
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BigOperators
namespace GapLaw.IntegralKernel.KernelSeries
open Foundations Foundations.HilbertTrace
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {ι : Type*} [Countable ι]

/-- Summable nuclear realizations with a summable uniform kernel
majorant realize their pointwise kernel sum, including its diagonal. -/
theorem realizes_tsum (K : ι → ℝ → ℝ → ℂ)
    (A : ι → NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (hA : ∀ i, KernelAssembly.Realizes (K i) (A i))
    (hAn : Summable (fun i => ‖A i‖))
    (M : ι → ℝ) (hM : ∀ i, 0≤M i) (hMs : Summable M)
    (hb : ∀ i x y, ‖K i x y‖≤M i) :
    KernelAssembly.Realizes (μ:=μ) (fun x y => ∑' i, K i x y) (∑' i, A i) := by
  have hAs : Summable A := hAn.of_norm
  have hdiag : Summable (fun i => ∫ x, ‖K i x x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le
      (fun i => integral_nonneg (fun x => norm_nonneg _)) _
      (hMs.mul_right (μ.real Set.univ))
    intro i
    calc
      _ ≤ ∫ _ : ℝ, M i ∂μ := integral_mono_ae (hA i).diagonal.norm
        (integrable_const _) (Eventually.of_forall (fun x => hb i x x))
      _ = _ := by simp [mul_comm]
  constructor
  · intro u
    let ev := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) u).comp
      (NuclearMap.toOperator (E:=Lp ℂ 2 μ) (F:=Lp ℂ 2 μ))
    have ho : (∑' i, A i).toContinuousLinearMap u=∑' i, (A i).toContinuousLinearMap u := by
      simpa only [ev,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
        NuclearMap.toOperator_apply] using ev.map_tsum hAs
    have hnorm : Summable (fun i => ‖(A i).toContinuousLinearMap u‖) := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hAn.mul_right ‖u‖)
      intro i
      exact ((A i).toContinuousLinearMap.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (by
          simpa only [NuclearMap.norm_eq_nuclearGauge] using norm_le_nuclearGauge (A i).nuclear)
          (norm_nonneg u))
    rw [ho]
    filter_upwards [ae_all_iff.mpr (fun i => (hA i).action u),
      Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hnorm)] with x hx hs
    have hu : Integrable (fun y => ‖u y‖) μ :=
      ((Lp.memLp u).integrable (by norm_num)).norm
    have hm : Summable (fun i => ∫ y, ‖K i x y*u y‖ ∂μ) := by
      apply Summable.of_nonneg_of_le
        (fun i => integral_nonneg (fun y => norm_nonneg _)) _
        (hMs.mul_right (∫ y, ‖u y‖ ∂μ))
      intro i
      calc
        _ ≤ ∫ y, M i*‖u y‖ ∂μ := integral_mono_ae (hx i).1.norm
          (hu.const_mul _) (Eventually.of_forall (fun y => by
            change ‖K i x y*u y‖≤M i*‖u y‖
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hb i x y) (norm_nonneg _)))
        _ = _ := integral_const_mul _ _
    have he : (fun y => (∑' i, K i x y)*u y)=(fun y => ∑' i, K i x y*u y) := by
      funext y
      exact (tsum_mul_right).symm
    constructor
    · rw [he]
      exact L1Summation.integrable_tsum _ (fun i => (hx i).1) hm
    · rw [hs,he]
      calc
        _ = ∑' i, ∫ y, K i x y*u y ∂μ := tsum_congr (fun i => (hx i).2)
        _ = _ := integral_tsum_of_summable_integral_norm (fun i => (hx i).1) hm
  · exact L1Summation.integrable_tsum _ (fun i => (hA i).diagonal) hdiag
  · calc
      trace (∑' i, A i)=∑' i, trace (A i) := trace.map_tsum hAs
      _ = ∑' i, ∫ x, K i x x ∂μ := tsum_congr (fun i => (hA i).trace_eq)
      _ = _ := integral_tsum_of_summable_integral_norm (fun i => (hA i).diagonal) hdiag

end GapLaw.IntegralKernel.KernelSeries
