/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.L2Kernel
import GapLaw.IntegralKernel.L1Summation
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace
namespace GapLaw.IntegralKernel.L2Series
open Foundations Foundations.HilbertTrace Foundations.Fredholm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def absLp (v : Lp ℂ 2 μ) : Lp ℝ 2 μ := (Lp.memLp v).norm.toLp (fun x => ‖v x‖)
lemma absLp_ae (v : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, absLp v x=‖v x‖ :=
  MemLp.coeFn_toLp _
lemma absLp_norm (v : Lp ℂ 2 μ) : ‖absLp v‖=‖v‖ := by
  rw [absLp,Lp.norm_toLp,eLpNorm_norm]
  exact (Lp.norm_def v).symm

section CountableFamily
variable {ι : Type*} [Countable ι]

/-- The nuclear mass hypothesis gives ae absolute summability of the rows. -/
theorem rows_summable (v w : ι → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) :
    ∀ᵐ x ∂μ, Summable (fun n => ‖v n x‖*‖w n‖) := by
  let g : ι → Lp ℝ 2 μ := fun n => ‖w n‖ • absLp (v n)
  have hg : Summable (fun n => ‖g n‖) := by
    simpa only [g,norm_smul,norm_norm,absLp_norm,mul_comm] using hm
  have hsum := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hg)
  have hgi : ∀ n, ∀ᵐ x ∂μ, g n x=‖w n‖*‖v n x‖ := by
    intro n
    filter_upwards [Lp.coeFn_smul ‖w n‖ (absLp (v n)),absLp_ae (v n)] with x hx hv
    simpa only [g,Pi.smul_apply,smul_eq_mul,hv] using hx
  filter_upwards [hsum,ae_all_iff.mpr hgi] with x hx hgi
  have he : (fun n => ‖v n x‖*‖w n‖)=(fun n => g n x) := by
    funext n
    rw [hgi n,mul_comm]
  rw [he]
  exact hx.summable
lemma separated_norm (v w : Lp ℂ 2 μ) :
    ‖L2Kernel.separated v w‖=‖v‖*‖w‖ := by
  rw [L2Kernel.separated,norm_nuclearRankOne,innerSL_apply_norm,mul_comm]

def operator (v w : ι → Lp ℂ 2 μ) : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  ∑' n, L2Kernel.separated (v n) (w n)

def kernel (v w : ι → Lp ℂ 2 μ) (x y : α) : ℂ :=
  ∑' n, v n x*conj (w n y)

def column (v w : ι → Lp ℂ 2 μ) (x : α) : Lp ℂ 2 μ :=
  ∑' n, conj (v n x) • w n

omit [Countable ι] in
lemma separated_summable (v w : ι → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) :
    Summable (fun n => L2Kernel.separated (v n) (w n)) := by
  apply Summable.of_norm
  simpa only [separated_norm] using hm

omit [Countable ι] in
lemma output_norm_summable (v w : ι → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) (u : Lp ℂ 2 μ) :
    Summable (fun n => ‖inner ℂ (w n) u • v n‖) := by
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (hm.mul_right ‖u‖)
  intro n
  rw [norm_smul]
  calc
    ‖inner ℂ (w n) u‖*‖v n‖ ≤ (‖w n‖*‖u‖)*‖v n‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = (‖v n‖*‖w n‖)*‖u‖ := by ring

omit [Countable ι] in
lemma operator_apply (v w : ι → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) (u : Lp ℂ 2 μ) :
    (operator v w).toContinuousLinearMap u=∑' n, inner ℂ (w n) u • v n := by
  let ev := (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) u).comp
    (NuclearMap.toOperator (E := Lp ℂ 2 μ) (F := Lp ℂ 2 μ))
  simpa only [operator,ev,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,NuclearMap.toOperator_apply,L2Kernel.separated_apply]
    using ev.map_tsum (separated_summable v w hm)

lemma operator_apply_ae (v w : ι → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ((operator v w).toContinuousLinearMap u) x=
      ∑' n, v n x*inner ℂ (w n) u := by
  rw [operator_apply v w hm u]
  have hs := Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr
    (output_norm_summable v w hm u))
  have he : ∀ n, ∀ᵐ x ∂μ, (inner ℂ (w n) u • v n : Lp ℂ 2 μ) x=
      v n x*inner ℂ (w n) u := by
    intro n
    filter_upwards [Lp.coeFn_smul (inner ℂ (w n) u) (v n)] with x hx
    simpa only [Pi.smul_apply,smul_eq_mul,mul_comm] using hx
  filter_upwards [hs,ae_all_iff.mpr he] with x hx he
  rw [hx]
  exact tsum_congr he

omit [Countable ι] in
lemma column_norm_summable (v w : ι → Lp ℂ 2 μ) (x : α)
    (hx : Summable (fun n => ‖v n x‖*‖w n‖)) :
    Summable (fun n => ‖conj (v n x) • w n‖) := by
  simpa only [norm_smul,Complex.norm_conj] using hx

lemma kernel_column (v w : ι → Lp ℂ 2 μ) (x : α)
    (hx : Summable (fun n => ‖v n x‖*‖w n‖)) :
    ∀ᵐ y ∂μ, kernel v w x y=conj (column v w x y) := by
  have hs := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr
    (column_norm_summable v w x hx))
  have he : ∀ n, ∀ᵐ y ∂μ, (conj (v n x) • w n : Lp ℂ 2 μ) y=
      conj (v n x)*w n y := by
    intro n
    filter_upwards [Lp.coeFn_smul (conj (v n x)) (w n)] with y hy
    simpa only [Pi.smul_apply,smul_eq_mul] using hy
  filter_upwards [hs,ae_all_iff.mpr he] with y hy he
  have hseries : HasSum (fun n => conj (v n x)*w n y) (column v w x y) := by
    simpa only [column,he] using hy
  have hc := Complex.hasSum_conj'.mpr hseries
  simpa only [kernel,map_mul,starRingEnd_apply,star_star] using hc.tsum_eq

omit [Countable ι] in
lemma column_inner (v w : ι → Lp ℂ 2 μ) (x : α)
    (hx : Summable (fun n => ‖v n x‖*‖w n‖)) (u : Lp ℂ 2 μ) :
    inner ℂ (column v w x) u=∑' n, v n x*inner ℂ (w n) u := by
  have hs := (Summable.of_norm (column_norm_summable v w x hx))
  simpa only [column,innerSLFlip_apply_apply,inner_smul_left,starRingEnd_apply,star_star]
    using (innerSLFlip ℂ u).map_tsum hs

/-- Summable L2 masses construct the countable nuclear integral kernel. -/
theorem integral_action (v w : ι → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => kernel v w x y*u y) μ ∧
      ((operator v w).toContinuousLinearMap u) x=∫ y, kernel v w x y*u y ∂μ := by
  filter_upwards [rows_summable v w hm,operator_apply_ae v w hm u] with x hx hu
  have hk := kernel_column v w x hx
  have he : (fun y => kernel v w x y*u y)=ᵐ[μ]
      (fun y => inner ℂ (column v w x y) (u y)) := by
    filter_upwards [hk] with y hy
    rw [hy,RCLike.inner_apply']
  constructor
  · exact (L2.integrable_inner (𝕜 := ℂ) (column v w x) u).congr he.symm
  · rw [integral_congr_ae he,← L2.inner_def,column_inner v w x hx u,hu]

lemma diagonal_integrable (v w : Lp ℂ 2 μ) :
    Integrable (fun x => v x*conj (w x)) μ := by
  simpa only [RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℂ) w v

lemma diagonal_mass (v w : Lp ℂ 2 μ) :
    (∫ x, ‖v x*conj (w x)‖ ∂μ)≤‖v‖*‖w‖ := by
  have he : (fun x => ‖v x*conj (w x)‖)=ᵐ[μ]
      (fun x => inner ℝ (absLp v x) (absLp w x)) := by
    filter_upwards [absLp_ae v,absLp_ae w] with x hv hw
    simp only [Real.inner_apply,hv,hw,norm_mul,Complex.norm_conj]
  rw [integral_congr_ae he,← L2.inner_def]
  calc
    inner ℝ (absLp v) (absLp w)≤‖inner ℝ (absLp v) (absLp w)‖ := le_abs_self _
    _ ≤ ‖absLp v‖*‖absLp w‖ := norm_inner_le_norm _ _
    _ = ‖v‖*‖w‖ := by rw [absLp_norm,absLp_norm]

/-- The diagonal series is integrable; the L1 conclusion follows from
summable L2 feature masses, including arbitrary countable coefficient indices. -/
theorem kernel_diagonal_integrable (v w : ι → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) :
    Integrable (fun x => kernel v w x x) μ := by
  apply L1Summation.integrable_tsum
    (fun n x => v n x*conj (w n x)) (fun n => diagonal_integrable (v n) (w n))
  exact Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
    (fun n => diagonal_mass (v n) (w n)) hm

/-- The diagonal trace law follows from an L1 majorant obtained from the L2
feature masses. -/
theorem trace_diagonal (v w : ι → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) :
    Foundations.HilbertTrace.trace (operator v w)=∫ x, kernel v w x x ∂μ := by
  have ht := (Foundations.HilbertTrace.trace (H := Lp ℂ 2 μ)).map_tsum
    (separated_summable v w hm)
  have hmass : Summable (fun n => ∫ x, ‖v n x*conj (w n x)‖ ∂μ) := by
    exact Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
      (fun n => diagonal_mass (v n) (w n)) hm
  simp only [L2Kernel.separated_trace] at ht
  exact ht.trans
    (integral_tsum_of_summable_integral_norm (fun n => diagonal_integrable (v n) (w n)) hmass)

end CountableFamily

/-- Finite feature truncations converge in the nuclear norm. -/
theorem partial_tendsto (v w : ℕ → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) :
    Tendsto (fun N => ∑ n∈Finset.range N, L2Kernel.separated (v n) (w n))
      atTop (𝓝 (operator v w)) := (separated_summable v w hm).hasSum.tendsto_sum_nat

theorem determinant_tendsto (v w : ℕ → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) (z : ℂ) :
    Tendsto (fun N => fredholmDet (∑ n∈Finset.range N, L2Kernel.separated (v n) (w n)) z)
      atTop (𝓝 (fredholmDet (operator v w) z)) :=
  (continuous_fredholmDet_operator z).continuousAt.tendsto.comp (partial_tendsto v w hm)

/-- Fredholm determinants of the constructed finite feature operators
converge uniformly on every closed complex disk, including the zero disk. -/
theorem determinant_uniform (v w : ℕ → Lp ℂ 2 μ)
    (hm : Summable (fun n => ‖v n‖*‖w n‖)) (R : ℝ) (hR : 0≤R) :
    TendstoUniformlyOn
      (fun N => fredholmDet (∑ n∈Finset.range N, L2Kernel.separated (v n) (w n)))
      (fredholmDet (operator v w)) atTop (Metric.closedBall 0 R) :=
  tendstoUniformlyOn_fredholmDet_of_tendsto _ _ (partial_tendsto v w hm) R hR

end GapLaw.IntegralKernel.L2Series
