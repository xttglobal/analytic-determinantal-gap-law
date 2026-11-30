/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Limit

/-! # Growth and nuclear-norm continuity of the Fredholm determinant

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Independent finite-rank
approximations pass the sharp bounds to their complex
limits. Bounded disks and nuclear balls retain an explicit common constant.
-/
noncomputable section
namespace Foundations.Fredholm
open scoped Topology
open Filter FiniteDeterminant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Growth of the Fredholm determinant in the nuclear norm. -/
theorem norm_fredholmDet_le_exp (A : NuclearMap H H) (z : ℂ) :
    ‖fredholmDet A z‖ ≤ Real.exp (‖z‖ * ‖A‖) := by
  have hr := (Real.continuous_exp.tendsto _).comp ((approximation_tendsto A).norm.const_mul ‖z‖)
  apply le_of_tendsto_of_tendsto (approximation_tendsto_fredholmDet A z).norm hr
  filter_upwards [] with n
  exact norm_finiteDet_le_exp_gauge _ (approximation_finite A n) z

/-- Sharp perturbation estimate for arbitrary nuclear operators. -/
theorem fredholmDet_perturbation_bound_sharp (A B : NuclearMap H H) (z : ℂ) :
    ‖fredholmDet A z - fredholmDet B z‖ ≤
      ‖z‖ * ‖A - B‖ * Real.exp (‖z‖ * (‖A‖ + ‖B‖)) := by
  have hl := ((approximation_tendsto_fredholmDet A z).sub
    (approximation_tendsto_fredholmDet B z)).norm
  have hnorm := ((approximation_tendsto A).sub (approximation_tendsto B)).norm
  have hexp := (Real.continuous_exp.tendsto _).comp
    (((approximation_tendsto A).norm.add (approximation_tendsto B).norm).const_mul ‖z‖)
  have hr := ((tendsto_const_nhds (x := ‖z‖)).mul hnorm).mul hexp
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [] with n
  exact Directional.finiteDet_perturbation_bound_nuclearNorm _ _
    (approximation_finite A n) (approximation_finite B n) z

/-- The weaker perturbation estimate, with an extra `1` in the exponent, follows from the sharp bound. -/
theorem fredholmDet_perturbation_bound (A B : NuclearMap H H) (z : ℂ) :
    ‖fredholmDet A z - fredholmDet B z‖ ≤
      ‖z‖ * ‖A - B‖ * Real.exp (1 + ‖z‖ * (‖A‖ + ‖B‖)) := by
  apply (fredholmDet_perturbation_bound_sharp A B z).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith

/-- A common quantitative continuity bound on every bounded disk and nuclear ball. -/
theorem fredholmDet_disk_ball_bound (A B : NuclearMap H H) (R M : ℝ) (hR : 0 ≤ R)
    (hAM : ‖A‖ ≤ M) (hBM : ‖B‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖fredholmDet A z - fredholmDet B z‖ ≤
      (R * Real.exp (R * (2 * M))) * ‖A - B‖ := by
  apply (fredholmDet_perturbation_bound_sharp A B z).trans
  calc
    _ ≤ R * ‖A - B‖ * Real.exp (R * (2 * M)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      · apply Real.exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_right hz (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by linarith) hR)
      · exact (Real.exp_pos _).le
      · positivity
    _ = _ := by ring

/-- Continuity in the nuclear operator variable follows from the sharp estimate. -/
theorem continuous_fredholmDet_operator (z : ℂ) :
    Continuous (fun A : NuclearMap H H => fredholmDet A z) := by
  apply continuous_iff_continuousAt.mpr
  intro A
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun B => norm_nonneg _)
    (fun B => fredholmDet_perturbation_bound_sharp B A z)
  have hi : Tendsto (fun B : NuclearMap H H => B) (𝓝 A) (𝓝 A) := tendsto_id
  have hnorm := (hi.sub (tendsto_const_nhds (x := A))).norm
  have hexp := (Real.continuous_exp.tendsto _).comp
    ((hi.norm.add (tendsto_const_nhds (x := ‖A‖))).const_mul ‖z‖)
  simpa using ((tendsto_const_nhds (x := ‖z‖)).mul hnorm).mul hexp

end Foundations.Fredholm
