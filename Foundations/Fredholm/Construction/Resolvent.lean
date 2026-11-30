/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.LogSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The nuclear Neumann resolvent and logarithm derivative

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. A norm-convergent
series of positive nuclear powers gives a nuclear resolvent whose
bounded-operator product with `1+zA` is exactly `A`.
-/
noncomputable section
open scoped Topology
namespace Foundations.Fredholm
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The nuclear Neumann series after its first factor. -/
def nuclearResolvent (A : NuclearMap H H) (z : ℂ) : NuclearMap H H :=
  ∑' n, ((-z)^n) • positivePower A n

/-- The mixed ideal estimate proves nuclear summability on the operator-norm domain. -/
theorem summable_nuclearResolvent (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    Summable (fun n => (-z)^n • positivePower A n) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg z) (norm_nonneg _)) hz).mul_right ‖A‖)
  intro n
  rw [norm_smul, norm_pow, norm_neg, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_positivePower_le A n) (pow_nonneg (norm_nonneg z) n)

/-- Trace continuity identifies the logarithm derivative series. -/
theorem trace_nuclearResolvent (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    trace (nuclearResolvent A z) = ∑' n, logDerivTerm A n z := by
  rw [nuclearResolvent, trace.map_tsum (summable_nuclearResolvent A z hz)]
  apply tsum_congr
  intro n
  rw [trace_smul]
  change (-z)^n * trace (positivePower A n) = (-1 : ℂ)^n * z^n * trace (positivePower A n)
  rw [neg_pow]

/-- The bounded Neumann sum is the bounded operator of the nuclear series. -/
theorem nuclearResolvent_operator (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    (nuclearResolvent A z).toContinuousLinearMap =
      (∑' n : ℕ, (-z • A.toContinuousLinearMap)^n) * A.toContinuousLinearMap := by
  have hnorm : ‖-z • A.toContinuousLinearMap‖ < 1 := by simpa [norm_smul] using hz
  have hs := summable_geometric_of_norm_lt_one hnorm
  change NuclearMap.toOperator (∑' n, (-z)^n • positivePower A n) = _
  rw [NuclearMap.toOperator.map_tsum (summable_nuclearResolvent A z hz), ← hs.tsum_mul_right]
  apply tsum_congr
  intro n
  simp only [NuclearMap.toOperator_apply, NuclearMap.toContinuousLinearMap_smul,
    positivePower_operator, smul_pow, smul_mul_assoc, pow_succ]

/-- The resolvent series solves the bounded operator equation. -/
theorem nuclearResolvent_equation (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    (1 + z • A.toContinuousLinearMap) * (nuclearResolvent A z).toContinuousLinearMap =
      A.toContinuousLinearMap := by
  rw [nuclearResolvent_operator A z hz, ← mul_assoc]
  have hnorm : ‖-z • A.toContinuousLinearMap‖ < 1 := by simpa [norm_smul] using hz
  have hh := mul_neg_geom_series (-z • A.toContinuousLinearMap) hnorm
  simpa using congrArg (fun f : H →L[ℂ] H => f * A.toContinuousLinearMap) hh

/-- The normalized logarithm derivative is the nuclear resolvent trace. -/
theorem normalizedLog_hasDerivAt_resolvent (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    HasDerivAt (normalizedLog A) (trace (nuclearResolvent A z)) z := by
  rw [trace_nuclearResolvent A z hz]
  exact normalizedLog_hasDerivAt A z hz

end Foundations.Fredholm
