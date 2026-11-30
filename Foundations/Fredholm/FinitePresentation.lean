/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.FiniteExpansion

/-! # Determinant of an arbitrary finite rank-one sum

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The synthesis and analysis maps identify every finite
rank-one presentation with its finite coefficient matrix.
-/
noncomputable section
namespace Foundations.FiniteDeterminant
open scoped BigOperators
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Synthesis from arbitrary finite coefficient coordinates. -/
def finiteSynthesis (v : ι → H) : (ι → ℂ) →ₗ[ℂ] H where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul, Finset.smul_sum]

/-- Analysis by the presenting functionals. -/
def finiteAnalysis (φ : ι → H →L[ℂ] ℂ) : H →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi (fun i => (φ i).toLinearMap)

theorem finiteSum_factorization (φ : ι → H →L[ℂ] ℂ) (v : ι → H) :
    (∑ i, (φ i).smulRight (v i)).toLinearMap = (finiteSynthesis v).comp (finiteAnalysis φ) := by
  ext x
  simp [finiteSynthesis, finiteAnalysis]

/-- Every finite sum has finite-dimensional range, also for an empty family. -/
theorem finiteRank_finiteSum (φ : ι → H →L[ℂ] ℂ) (v : ι → H) :
    IsFiniteRank (∑ i, (φ i).smulRight (v i)) := by
  change FiniteDimensional ℂ (LinearMap.range _)
  rw [finiteSum_factorization]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

/-- Sylvester's determinant formula for the finite rank-one sum. -/
theorem finiteDet_finiteSum (φ : ι → H →L[ℂ] ℂ) (v : ι → H) (z : ℂ) :
    finiteDet (∑ i, (φ i).smulRight (v i)) (finiteRank_finiteSum φ v) z =
      ((1 : Matrix ι ι ℂ) + z • Matrix.of (fun i j => φ i (v j))).det := by
  rw [finiteDet_eq_factorization _ _ (finiteSynthesis v) (finiteAnalysis φ)
    (finiteSum_factorization φ v), ← LinearMap.det_toMatrix']
  have hm : LinearMap.toMatrix' ((finiteAnalysis φ).comp (finiteSynthesis v)) =
      Matrix.of (fun i j => φ i (v j)) := by
    ext i j
    simp [LinearMap.toMatrix', finiteSynthesis, finiteAnalysis]
  simp only [map_add, map_smul, LinearMap.toMatrix'_id, hm]

/-- Exponential bound for every finite rank-one presentation. -/
theorem norm_finiteDet_finiteSum_le_exp (φ : ι → H →L[ℂ] ℂ) (v : ι → H) (z : ℂ) :
    ‖finiteDet (∑ i, (φ i).smulRight (v i)) (finiteRank_finiteSum φ v) z‖ ≤
      Real.exp (‖z‖ * ∑ i, ‖φ i‖ * ‖v i‖) := by
  rw [finiteDet_finiteSum]
  exact norm_det_one_add_smul_crossGram_le_exp φ v z

end Foundations.FiniteDeterminant
