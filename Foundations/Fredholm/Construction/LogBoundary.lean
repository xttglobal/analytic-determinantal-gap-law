/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.LogIdentity
import Foundations.Fredholm.Construction.LogContinuity
import Foundations.Fredholm.Construction.InvertibleBoundary

/-! # Special cases of the normalized Fredholm logarithm

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The series
has zero normalization, admits zero operator and zero space, and its
rank-one specialization preserves the dual pairing without conjugation.
-/
noncomputable section
namespace Foundations.Fredholm
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp] theorem positivePower_zero_operator (n : ℕ) : positivePower (0 : NuclearMap H H) n = 0 := by
  simp [positivePower]

/-- Zero operator has zero normalized logarithm at every scalar. -/
@[simp] theorem normalizedLog_zero_operator (z : ℂ) : normalizedLog (0 : NuclearMap H H) z = 0 := by
  simp [normalizedLog, logTerm]

/-- Operator norm zero forces the nuclear operator and its logarithm to vanish. -/
theorem normalizedLog_of_operator_norm_zero (A : NuclearMap H H)
    (hA : ‖A.toContinuousLinearMap‖ = 0) (z : ℂ) : normalizedLog A z = 0 := by
  have ha : A = 0 := NuclearMap.ext (norm_eq_zero.mp hA)
  rw [ha, normalizedLog_zero_operator]

/-- The zero Hilbert space is included in the normalized series identity. -/
theorem normalizedLog_zero_space [Subsingleton H] (A : NuclearMap H H) (z : ℂ) :
    normalizedLog A z = 0 ∧ Complex.exp (normalizedLog A z) = fredholmDet A z := by
  have ha : A = 0 := NuclearMap.ext (Subsingleton.elim _ _)
  simp [ha]

/-- Positive rank-one powers retain the complex dual pairing. -/
theorem positivePower_rankOne (φ : H →L[ℂ] ℂ) (v : H) (n : ℕ) :
    positivePower (nuclearRankOne φ v) n = (φ v)^n • nuclearRankOne φ v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [positivePower_succ, ih]
    apply NuclearMap.ext
    ext x
    simp [ContinuousLinearMap.comp_apply, nuclearRankOne, pow_succ, smul_smul]
    ring

/-- The exact scalar trace-logarithm series for rank one. -/
theorem normalizedLog_rankOne (φ : H →L[ℂ] ℂ) (v : H) (z : ℂ) :
    normalizedLog (nuclearRankOne φ v) z =
      ∑' n : ℕ, (-1 : ℂ)^n / (n+1 : ℂ) * z^(n+1) * (φ v)^(n+1) := by
  unfold normalizedLog
  apply tsum_congr
  intro n
  rw [logTerm, positivePower_rankOne, trace_smul, trace_nuclearRankOne, ← pow_succ]

/-- A nilpotent rank-one operator has identically zero normalized logarithm. -/
theorem normalizedLog_nilpotent_rankOne (φ : H →L[ℂ] ℂ) (v : H) (hv : φ v = 0) (z : ℂ) :
    normalizedLog (nuclearRankOne φ v) z = 0 := by
  rw [normalizedLog_rankOne]
  simp [hv]

/-- The normalized trace branch is nonvanishing after exponentiation throughout its domain. -/
theorem fredholmDet_ne_zero_on_log_domain (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) : fredholmDet A z ≠ 0 := by
  rw [← exp_normalizedLog_eq_fredholmDet A z hz]
  exact Complex.exp_ne_zero _

end Foundations.Fredholm
