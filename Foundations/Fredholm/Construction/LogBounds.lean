/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.PowerContinuity
import Foundations.Fredholm.Construction.LogSeries

/-! # Uniform nuclear perturbation bounds for the normalized logarithm

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. The factor from
positive-power telescoping cancels the positive logarithm denominator.
A geometric sum controls the difference on each common interior disk.
-/
noncomputable section
namespace Foundations.Fredholm
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact cancellation of the positive denominator in the logarithm perturbation bound. -/
theorem norm_logTerm_sub_le (A B : NuclearMap H H) (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hA : ‖A.toContinuousLinearMap‖ ≤ M) (hB : ‖B.toContinuousLinearMap‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖logTerm A n z - logTerm B n z‖ ≤ R * (R*M)^n * ‖A-B‖ := by
  have he : logTerm A n z - logTerm B n z =
      ((-1 : ℂ)^n / (n+1 : ℂ) * z^(n+1)) * (trace (positivePower A n) - trace (positivePower B n)) := by
    unfold logTerm
    ring
  rw [he, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_neg, norm_one, one_pow]
  have hn : ‖(n+1 : ℂ)‖ = (n+1 : ℝ) := by
    rw [show (n+1 : ℂ) = ((n+1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast
    rfl
  rw [hn]
  have ht := (norm_trace_sub_le (positivePower A n) (positivePower B n)).trans
    (norm_positivePower_sub_le A B M hM hA hB n)
  have hn0 : 0 < (n+1 : ℝ) := by positivity
  calc
    _ ≤ (1 / (n+1 : ℝ) * R^(n+1)) * ((n+1 : ℝ) * M^n * ‖A-B‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity))
        ht (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, pow_succ]; field_simp <;> ring

/-- Disk-uniform logarithm perturbation bound on operator-norm balls. -/
theorem normalizedLog_perturbation_bound (A B : NuclearMap H H) (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hA : ‖A.toContinuousLinearMap‖ ≤ M) (hB : ‖B.toContinuousLinearMap‖ ≤ M)
    (hRM : R*M < 1) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖normalizedLog A z - normalizedLog B z‖ ≤ R / (1-R*M) * ‖A-B‖ := by
  have ha : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1 :=
    (mul_le_mul hz hA (norm_nonneg _) hR).trans_lt hRM
  have hb : ‖z‖ * ‖B.toContinuousLinearMap‖ < 1 :=
    (mul_le_mul hz hB (norm_nonneg _) hR).trans_lt hRM
  have hsA := (summable_norm_logTerm A z ha).of_norm
  have hsB := (summable_norm_logTerm B z hb).of_norm
  have hg := (summable_geometric_of_lt_one (mul_nonneg hR hM) hRM).mul_left (R * ‖A-B‖)
  have hbound (n : ℕ) : ‖logTerm A n z - logTerm B n z‖ ≤ R * ‖A-B‖ * (R*M)^n := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using norm_logTerm_sub_le A B M R hM hR hA hB z hz n
  have hnorm := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hg
  rw [normalizedLog, normalizedLog, ← hsA.tsum_sub hsB]
  calc
    _ ≤ ∑' n, R * ‖A-B‖ * (R*M)^n := (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hbound hg)
    _ = R / (1-R*M) * ‖A-B‖ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (mul_nonneg hR hM) hRM]
      ring

end Foundations.Fredholm
