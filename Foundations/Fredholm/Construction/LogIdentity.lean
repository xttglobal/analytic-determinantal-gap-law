/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Jacobi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # The branch-correct Fredholm trace logarithm

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The determinant
and exponential of the normalized trace series solve the same scalar
differential identity. Their normalized product is constant on each
interior disk. No principal logarithm is selected.
-/
noncomputable section
open scoped Topology
open Set Metric
namespace Foundations.Fredholm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The determinant multiplied by the inverse trace exponential has zero derivative. -/
theorem determinant_exp_neg_log_hasDerivAt_zero (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    HasDerivAt (fun w => fredholmDet A w * Complex.exp (-normalizedLog A w)) 0 z := by
  have hd := fredholmDet_hasDerivAt_resolvent A z hz
  have hl := normalizedLog_hasDerivAt_resolvent A z hz
  have he := (Complex.hasDerivAt_exp (-normalizedLog A z)).comp z hl.neg
  have hh : HasDerivAt (fun w => fredholmDet A w * Complex.exp (-normalizedLog A w))
      (fredholmDet A z * HilbertTrace.trace (nuclearResolvent A z) * Complex.exp (-normalizedLog A z) +
        fredholmDet A z * (Complex.exp (-normalizedLog A z) * -HilbertTrace.trace (nuclearResolvent A z))) z := hd.mul he
  convert hh using 1 <;> ring

/-- Exponentiation of the normalized trace series gives the determinant. -/
theorem exp_normalizedLog_eq_fredholmDet (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    Complex.exp (normalizedLog A z) = fredholmDet A z := by
  obtain ⟨R, hR, hzR, hRa⟩ := exists_log_radius A z hz
  let f : ℂ → ℂ := fun w => fredholmDet A w * Complex.exp (-normalizedLog A w)
  have hh (w : ℂ) (hw : w ∈ ball 0 R) : HasDerivAt f 0 w := by
    apply determinant_exp_neg_log_hasDerivAt_zero
    exact (mul_le_mul_of_nonneg_right (le_of_lt (by simpa using hw)) (norm_nonneg _)).trans_lt hRa
  have hc : f z = f 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) R).isPreconnected
    (fun w hw => (hh w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hh w hw).deriv) (by simpa using hzR) (mem_ball_self hR)
  have hc1 : fredholmDet A z * Complex.exp (-normalizedLog A z) = 1 := by simpa [f] using hc
  have hm := congrArg (fun c : ℂ => c * Complex.exp (normalizedLog A z)) hc1
  simpa [mul_assoc, ← Complex.exp_add] using hm.symm

/-- For finite rank, the exponential of the normalized logarithm is the finite-range determinant. -/
theorem exp_normalizedLog_eq_finiteValue (A : NuclearMap H H)
    (hA : HilbertTrace.IsFiniteRank A.toContinuousLinearMap) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    Complex.exp (normalizedLog A z) = finiteValue A hA z := by
  rw [exp_normalizedLog_eq_fredholmDet A z hz, fredholmDet_finiteRank A hA]

/-- The gap convention is the same normalized branch after substituting `z = -κ`. -/
theorem exp_normalizedLog_gap (A : NuclearMap H H) (κ : ℂ)
    (hκ : ‖κ‖ * ‖A.toContinuousLinearMap‖ < 1) :
    Complex.exp (normalizedLog A (-κ)) = fredholmDet A (-κ) :=
  exp_normalizedLog_eq_fredholmDet A (-κ) (by simpa using hκ)

end Foundations.Fredholm
