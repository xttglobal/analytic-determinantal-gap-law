/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Product
import Foundations.Trace.Continuous

/-! # Positive nuclear powers with operator-norm control

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. Every positive
power is the bounded-operator power. The mixed ideal estimate
retains the operator norm in every factor after the first.
-/
noncomputable section
namespace Foundations.Fredholm
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The positive power indexed by `n` is the `(n+1)`st power. -/
def positivePower (A : NuclearMap H H) (n : ℕ) : NuclearMap H H :=
  NuclearMap.precompose (A.toContinuousLinearMap ^ n) A

@[simp] theorem positivePower_operator (A : NuclearMap H H) (n : ℕ) :
    (positivePower A n).toContinuousLinearMap = A.toContinuousLinearMap ^ (n + 1) := by
  change A.toContinuousLinearMap * A.toContinuousLinearMap ^ n = _
  rw [pow_succ']

@[simp] theorem positivePower_zero (A : NuclearMap H H) : positivePower A 0 = A := by
  apply NuclearMap.ext
  simp

/-- The nuclear norm occurs once; all remaining factors use the operator norm. -/
theorem norm_positivePower_le (A : NuclearMap H H) (n : ℕ) :
    ‖positivePower A n‖ ≤ ‖A.toContinuousLinearMap‖ ^ n * ‖A‖ := by
  by_cases hn : n = 0
  · simp [hn]
  calc
    _ ≤ ‖A‖ * ‖A.toContinuousLinearMap ^ n‖ := nuclearGauge_precompose_le A.nuclear _
    _ ≤ ‖A‖ * ‖A.toContinuousLinearMap‖ ^ n := mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.pos_of_ne_zero hn)) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- Trace powers inherit the sharp mixed ideal bound. -/
theorem norm_trace_positivePower_le (A : NuclearMap H H) (n : ℕ) :
    ‖trace (positivePower A n)‖ ≤ ‖A.toContinuousLinearMap‖ ^ n * ‖A‖ :=
  (norm_trace_apply_le _).trans (norm_positivePower_le A n)

end Foundations.Fredholm
