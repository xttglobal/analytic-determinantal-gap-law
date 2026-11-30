/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.LogBoundary

/-! # The analytic normalized Fredholm logarithm

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The analytic domain
is the operator-norm disk. The trace series uses positive
powers, and no equality with principal `Complex.log` is asserted.
-/
noncomputable section
open scoped Topology
namespace Foundations.Fredholm
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full operator-norm domain, including all scalars for the zero operator. -/
def logDomain (A : NuclearMap H H) : Set ℂ := {z | ‖z‖ * ‖A.toContinuousLinearMap‖ < 1}

theorem isOpen_logDomain (A : NuclearMap H H) : IsOpen (logDomain A) :=
  isOpen_lt (continuous_norm.mul_const _) continuous_const

/-- Complex analyticity of the normalized trace-power series. -/
theorem normalizedLog_analyticOnNhd (A : NuclearMap H H) :
    AnalyticOnNhd ℂ (normalizedLog A) (logDomain A) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_logDomain A)
  exact fun z hz => (normalizedLog_hasDerivAt A z hz).differentiableAt.differentiableWithinAt

/-- The usual positive-power sign and denominator agree with the definition. -/
theorem normalizedLog_series (A : NuclearMap H H) (z : ℂ) :
    normalizedLog A z = ∑' n : ℕ, (-1 : ℂ)^(n+2) * z^(n+1) *
      trace (positivePower A n) / (n+1 : ℂ) := by
  unfold normalizedLog
  apply tsum_congr
  intro n
  unfold logTerm
  rw [pow_add]
  norm_num
  ring

/-- Ordinary initial partial sums converge uniformly on each interior closed disk. -/
theorem logSeries_initial_tendstoUniformlyOn (A : NuclearMap H H) (R : ℝ) (hR : 0 ≤ R)
    (hRa : R * ‖A.toContinuousLinearMap‖ < 1) :
    TendstoUniformlyOn (fun N : ℕ => fun z => ∑ n ∈ Finset.range N, logTerm A n z)
      (normalizedLog A) Filter.atTop (Metric.closedBall 0 R) := by
  apply tendstoUniformlyOn_tsum_nat
    ((summable_geometric_of_lt_one (mul_nonneg hR (norm_nonneg _)) hRa).mul_left (R * ‖A‖))
  intro n z hz
  have hh := norm_logTerm_le A n z R hR (by simpa using hz)
  convert hh using 1 <;> ring

/-- The normalized analytic branch, its series and exponential identity hold together. -/
theorem normalizedLog_contract (A : NuclearMap H H) :
    normalizedLog A 0 = 0 ∧ AnalyticOnNhd ℂ (normalizedLog A) (logDomain A) ∧
      ∀ z ∈ logDomain A, Complex.exp (normalizedLog A z) = fredholmDet A z :=
  ⟨normalizedLog_zero A, normalizedLog_analyticOnNhd A, fun z hz => exp_normalizedLog_eq_fredholmDet A z hz⟩

end Foundations.Fredholm
