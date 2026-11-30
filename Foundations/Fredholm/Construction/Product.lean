/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Continuity

/-! # Nuclear products and their limits

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. The two ideal
bounds control noncommuting products in nuclear norm.
-/
noncomputable section
open scoped Topology
open Filter
namespace Foundations.Fredholm
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Composition of two nuclear operators. -/
def product (A B : NuclearMap H H) : NuclearMap H H :=
  NuclearMap.postcompose A.toContinuousLinearMap B

@[simp] theorem product_operator (A B : NuclearMap H H) :
    (product A B).toContinuousLinearMap = A.toContinuousLinearMap.comp B.toContinuousLinearMap := rfl

/-- The left factor is measured in operator norm. -/
theorem norm_product_le_left (A B : NuclearMap H H) :
    ‖product A B‖ ≤ ‖A.toContinuousLinearMap‖ * ‖B‖ :=
  nuclearGauge_postcompose_le B.nuclear A.toContinuousLinearMap

/-- The right factor is measured in operator norm. -/
theorem norm_product_le_right (A B : NuclearMap H H) :
    ‖product A B‖ ≤ ‖A‖ * ‖B.toContinuousLinearMap‖ :=
  nuclearGauge_precompose_le A.nuclear B.toContinuousLinearMap

/-- Exact mixed ideal estimate; neither pair is required to commute. -/
theorem norm_product_sub_le (A' B' A B : NuclearMap H H) :
    ‖product A' B' - product A B‖ ≤
      ‖A'.toContinuousLinearMap‖ * ‖B' - B‖ + ‖A' - A‖ * ‖B.toContinuousLinearMap‖ := by
  have h : product A' B' - product A B = product A' (B' - B) + product (A' - A) B := by
    apply NuclearMap.ext
    ext x
    simp [ContinuousLinearMap.comp_apply, sub_add_sub_cancel]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_product_le_left _ _) (norm_product_le_right _ _))

/-- Independent nuclear approximations have convergent products. -/
theorem product_tendsto (u v : ℕ → NuclearMap H H) (A B : NuclearMap H H)
    (hu : Tendsto u atTop (𝓝 A)) (hv : Tendsto v atTop (𝓝 B)) :
    Tendsto (fun n => product (u n) (v n)) atTop (𝓝 (product A B)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hop := (NuclearMap.toOperator.continuous.tendsto A).comp hu
  have hr := (hop.norm.mul (hv.sub (tendsto_const_nhds (x := B))).norm).add
    ((hu.sub (tendsto_const_nhds (x := A))).norm.mul_const ‖B.toContinuousLinearMap‖)
  have hr0 : Tendsto (fun n => ‖(u n).toContinuousLinearMap‖ * ‖v n - B‖ +
      ‖u n - A‖ * ‖B.toContinuousLinearMap‖) atTop (𝓝 0) := by
    simpa using hr
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => norm_product_sub_le (u n) (v n) A B) hr0

/-- A finite-range left factor makes the product finite range. -/
theorem finiteRank_product (A B : NuclearMap H H) (hA : IsFiniteRank A.toContinuousLinearMap) :
    IsFiniteRank (product A B).toContinuousLinearMap := by
  letI := hA
  exact Submodule.finiteDimensional_of_le
    (LinearMap.range_comp_le_range B.toContinuousLinearMap.toLinearMap A.toContinuousLinearMap.toLinearMap)

end Foundations.Fredholm
