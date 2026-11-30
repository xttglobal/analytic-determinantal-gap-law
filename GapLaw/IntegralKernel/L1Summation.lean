/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
namespace GapLaw.IntegralKernel.L1Summation
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {ι : Type*} [Countable ι]
/-- The pointwise sum is integrable when the integral norms are summable.
The proof constructs the L1 sum and identifies its representative. -/
theorem integrable_tsum (f : ι → α → ℂ) (hf : ∀ i, Integrable (f i) μ)
    (hm : Summable (fun i => ∫ x, ‖f i x‖ ∂μ)) :
    Integrable (fun x => ∑' i, f i x) μ := by
  let g : ι → Lp ℂ 1 μ := fun i => (hf i).toL1 (f i)
  have hnorm (i : ι) : ‖g i‖=∫ x, ‖f i x‖ ∂μ := by
    rw [Integrable.norm_toL1_eq_lintegral_norm]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun x => norm_nonneg (f i x))) (hf i).norm.aestronglyMeasurable).symm
  have hg : Summable (fun i => ‖g i‖) := by simpa only [hnorm] using hm
  have hs := Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hg)
  have he : ∀ i, ∀ᵐ x ∂μ, g i x=f i x := fun i => MemLp.coeFn_toLp _
  apply (L1.integrable_coeFn (∑' i, g i)).congr
  filter_upwards [hs,ae_all_iff.mpr he] with x hx he
  rw [hx]
  exact tsum_congr he
end GapLaw.IntegralKernel.L1Summation
