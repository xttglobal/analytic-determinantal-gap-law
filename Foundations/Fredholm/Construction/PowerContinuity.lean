/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Powers

/-! # Nuclear continuity and telescoping bounds for positive powers

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. The powers
satisfy a mixed ideal telescoping estimate on operator-norm balls.
-/
noncomputable section
open scoped Topology
open Filter
namespace Foundations.Fredholm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive powers satisfy the ordered product recursion. -/
theorem positivePower_succ (A : NuclearMap H H) (n : ℕ) :
    positivePower A (n+1) = product A (positivePower A n) := by
  apply NuclearMap.ext
  simp only [positivePower_operator, product_operator]
  change A.toContinuousLinearMap^(n+1+1) = A.toContinuousLinearMap * A.toContinuousLinearMap^(n+1)
  rw [pow_succ']

/-- Every positive power converges in nuclear norm along arbitrary nuclear approximations. -/
theorem positivePower_tendsto (u : ℕ → NuclearMap H H) (A : NuclearMap H H)
    (hu : Tendsto u atTop (𝓝 A)) (n : ℕ) :
    Tendsto (fun k => positivePower (u k) n) atTop (𝓝 (positivePower A n)) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    simpa only [positivePower_succ] using
      product_tendsto u (fun k => positivePower (u k) n) A (positivePower A n) hu ih

/-- Telescoping uses operator norm in each factor outside the nuclear difference. -/
theorem norm_positivePower_sub_le (A B : NuclearMap H H) (M : ℝ) (hM : 0 ≤ M)
    (hA : ‖A.toContinuousLinearMap‖ ≤ M) (hB : ‖B.toContinuousLinearMap‖ ≤ M) (n : ℕ) :
    ‖positivePower A n - positivePower B n‖ ≤ (n+1 : ℝ) * M^n * ‖A-B‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [positivePower_succ, positivePower_succ]
    have hop : ‖(positivePower B n).toContinuousLinearMap‖ ≤ M^(n+1) := by
      rw [positivePower_operator]
      exact (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hB (n+1))
    calc
      _ ≤ ‖A.toContinuousLinearMap‖ * ‖positivePower A n - positivePower B n‖ +
          ‖A-B‖ * ‖(positivePower B n).toContinuousLinearMap‖ := norm_product_sub_le _ _ _ _
      _ ≤ M * ((n+1 : ℝ) * M^n * ‖A-B‖) + ‖A-B‖ * M^(n+1) :=
        add_le_add (mul_le_mul hA ih (norm_nonneg _) hM)
          (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
      _ = _ := by push_cast; rw [pow_succ]; ring

end Foundations.Fredholm
