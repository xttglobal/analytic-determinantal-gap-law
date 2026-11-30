/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.LogBounds

/-! # Logarithm convergence under independent nuclear approximation

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. Operator-norm
convergence supplies an eventual common interior disk. The
logarithm perturbation bound gives uniform convergence there.
-/
noncomputable section
open scoped Topology
open Filter Metric
namespace Foundations.Fredholm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every nuclear approximation has disk-uniform normalized logarithm convergence. -/
theorem normalizedLog_tendstoUniformlyOn (u : ℕ → NuclearMap H H) (A : NuclearMap H H)
    (hu : Tendsto u atTop (𝓝 A)) (R : ℝ) (hR : 0 ≤ R)
    (hRA : R * ‖A.toContinuousLinearMap‖ < 1) :
    TendstoUniformlyOn (fun n => normalizedLog (u n)) (normalizedLog A) atTop (closedBall 0 R) := by
  by_cases hr : R = 0
  · subst R
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun n z hz => by
      have hz0 : z = 0 := by simpa using hz
      subst z
      simpa using hε
  have hrp : 0 < R := lt_of_le_of_ne hR (Ne.symm hr)
  obtain ⟨M, hAM, hMR⟩ := exists_between ((lt_div_iff₀ hrp).mpr (by simpa [mul_comm] using hRA))
  have hM : 0 ≤ M := (norm_nonneg _).trans hAM.le
  have hRM : R*M < 1 := by simpa [mul_comm] using (lt_div_iff₀ hrp).mp hMR
  have hop := ((NuclearMap.toOperator.continuous.tendsto A).comp hu).norm
  have hbound : ∀ᶠ n in atTop, ‖(u n).toContinuousLinearMap‖ ≤ M :=
    (hop.eventually (gt_mem_nhds hAM)).mono fun n hn => hn.le
  let K := R / (1-R*M)
  have hK : 0 ≤ K := div_nonneg hR (by linarith)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hs := (tendsto_iff_norm_sub_tendsto_zero.mp hu).eventually
    (gt_mem_nhds (by positivity : 0 < ε / (K+1)))
  filter_upwards [hbound, hs] with n hn hsmall
  intro z hz
  rw [dist_comm, dist_eq_norm]
  apply (normalizedLog_perturbation_bound (u n) A M R hM hR hn hAM.le hRM z
    (by simpa using hz)).trans_lt
  have he := (lt_div_iff₀ (by positivity : 0 < K+1)).mp hsmall
  change K * ‖u n - A‖ < ε
  nlinarith [norm_nonneg (u n - A)]

end Foundations.Fredholm
