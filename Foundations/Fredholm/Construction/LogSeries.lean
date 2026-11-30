/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.LogTerms

/-! # The normalized trace logarithm on the operator-norm disk

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Absolute geometric
bounds prove disk-uniform convergence and termwise differentiation of the
trace series. Its normalization is zero at zero.
-/
noncomputable section
open scoped Topology
open Filter Set Metric
namespace Foundations.Fredholm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The normalized trace-power series, indexed by positive powers. -/
def normalizedLog (A : NuclearMap H H) (z : ℂ) : ℂ := ∑' n, logTerm A n z

@[simp] theorem normalizedLog_zero (A : NuclearMap H H) : normalizedLog A 0 = 0 := by
  simp [normalizedLog]

/-- Every point of the operator-norm disk lies in a strictly smaller bounded disk. -/
theorem exists_log_radius (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    ∃ R : ℝ, 0 < R ∧ ‖z‖ < R ∧ R * ‖A.toContinuousLinearMap‖ < 1 := by
  by_cases ha : ‖A.toContinuousLinearMap‖ = 0
  · exact ⟨‖z‖ + 1, by positivity, by linarith, by simp [ha]⟩
  have ha0 : 0 < ‖A.toContinuousLinearMap‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
  obtain ⟨R, hRz, hRa⟩ := exists_between ((lt_div_iff₀ ha0).mpr hz)
  exact ⟨R, (norm_nonneg z).trans_lt hRz, hRz, (lt_div_iff₀ ha0).mp hRa⟩

/-- Absolute convergence on the full operator-norm domain. -/
theorem summable_norm_logTerm (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) : Summable (fun n => ‖logTerm A n z‖) := by
  have hg := (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg z) (norm_nonneg _)) hz).mul_left
    (‖z‖ * ‖A‖)
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hg
  intro n
  convert norm_logTerm_le A n z ‖z‖ (norm_nonneg z) le_rfl using 1 <;> ring

/-- Uniform convergence of the partial sums on every strictly interior closed disk. -/
theorem logSeries_tendstoUniformlyOn (A : NuclearMap H H) (R : ℝ) (hR : 0 ≤ R)
    (hRa : R * ‖A.toContinuousLinearMap‖ < 1) :
    TendstoUniformlyOn (fun s : Finset ℕ => fun z => ∑ n ∈ s, logTerm A n z)
      (normalizedLog A) atTop (closedBall 0 R) := by
  apply tendstoUniformlyOn_tsum
    ((summable_geometric_of_lt_one (mul_nonneg hR (norm_nonneg _)) hRa).mul_left (R * ‖A‖))
  intro n z hz
  have hh := norm_logTerm_le A n z R hR (by simpa using hz)
  convert hh using 1 <;> ring

/-- Termwise complex differentiation on any interior open disk. -/
theorem normalizedLog_hasDerivAt_of_radius (A : NuclearMap H H) (R : ℝ) (hR : 0 < R)
    (hRa : R * ‖A.toContinuousLinearMap‖ < 1) (z : ℂ) (hz : ‖z‖ < R) :
    HasDerivAt (normalizedLog A) (∑' n, logDerivTerm A n z) z := by
  apply hasDerivAt_tsum_of_isPreconnected
    ((summable_geometric_of_lt_one (mul_nonneg hR.le (norm_nonneg _)) hRa).mul_right ‖A‖)
    isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun n w _ => logTerm_hasDerivAt A n w)
    (fun n w hw => norm_logDerivTerm_le A n w R hR.le (le_of_lt (by simpa using hw)))
    (mem_ball_self hR) (by simp) (by simpa using hz)

/-- The trace logarithm is complex differentiable on the full operator-norm disk. -/
theorem normalizedLog_hasDerivAt (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    HasDerivAt (normalizedLog A) (∑' n, logDerivTerm A n z) z := by
  obtain ⟨R, hR, hzR, hRa⟩ := exists_log_radius A z hz
  exact normalizedLog_hasDerivAt_of_radius A R hR hRa z hzR

end Foundations.Fredholm
