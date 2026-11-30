/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Powers
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Normalized trace-logarithm terms and geometric majorants

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The positive power
index keeps every denominator nonzero. All majorants use the
operator norm, with one nuclear norm factor.
-/
noncomputable section
namespace Foundations.Fredholm
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `(n+1)`st term of the normalized logarithm series. -/
def logTerm (A : NuclearMap H H) (n : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ n / (n + 1 : ℂ) * z ^ (n + 1) * trace (positivePower A n)

/-- The scalar derivative of a logarithm term. -/
def logDerivTerm (A : NuclearMap H H) (n : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * z ^ n * trace (positivePower A n)

@[simp] theorem logTerm_zero (A : NuclearMap H H) (n : ℕ) : logTerm A n 0 = 0 := by
  simp [logTerm]

theorem logTerm_hasDerivAt (A : NuclearMap H H) (n : ℕ) (z : ℂ) :
    HasDerivAt (logTerm A n) (logDerivTerm A n z) z := by
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h := (((hasDerivAt_id z).pow (n + 1)).const_mul ((-1 : ℂ)^n / (n + 1 : ℂ))).mul_const
    (trace (positivePower A n))
  have h' : HasDerivAt (fun w : ℂ => (-1 : ℂ)^n / (n+1 : ℂ) * w^(n+1) *
      trace (positivePower A n))
      ((-1 : ℂ)^n / (n+1 : ℂ) * ((n+1 : ℂ) * z^n) * trace (positivePower A n)) z := by
    simpa using h
  have he : (-1 : ℂ)^n / (n+1 : ℂ) * ((n+1 : ℂ) * z^n) * trace (positivePower A n) =
      logDerivTerm A n z := by
    unfold logDerivTerm
    field_simp
  rw [he] at h'
  exact h'

/-- Closed-disk derivative majorant with the operator norm as its geometric ratio. -/
theorem norm_logDerivTerm_le (A : NuclearMap H H) (n : ℕ) (z : ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖logDerivTerm A n z‖ ≤ (R * ‖A.toContinuousLinearMap‖)^n * ‖A‖ := by
  simp only [logDerivTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ R ^ n * (‖A.toContinuousLinearMap‖ ^ n * ‖A‖) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz n) (norm_trace_positivePower_le A n)
        (norm_nonneg _) (pow_nonneg hR n)
    _ = _ := by rw [mul_pow]; ring

/-- The terms admit an absolute geometric majorant on the same disk. -/
theorem norm_logTerm_le (A : NuclearMap H H) (n : ℕ) (z : ℂ)
    (R : ℝ) (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖logTerm A n z‖ ≤ R * ((R * ‖A.toContinuousLinearMap‖)^n * ‖A‖) := by
  have he : logTerm A n z = (z / (n + 1 : ℂ)) * logDerivTerm A n z := by
    unfold logTerm logDerivTerm
    rw [pow_succ]
    ring
  rw [he, norm_mul, norm_div]
  have hd : ‖z‖ / ‖(n + 1 : ℂ)‖ ≤ R := by
    have hn : 1 ≤ ‖(n + 1 : ℂ)‖ := by
      rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact (div_le_self (norm_nonneg z) hn).trans hz
  exact mul_le_mul hd (norm_logDerivTerm_le A n z R hR hz) (norm_nonneg _) hR

end Foundations.Fredholm
