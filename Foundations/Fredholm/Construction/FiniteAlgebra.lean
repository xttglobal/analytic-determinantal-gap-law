/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Approximation

/-! # Scalar algebra and polynomials for finite determinants

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. A fixed finite
range gives a determinant polynomial in the scalar parameter. A containing
range compares scalar multiples, including a zero scalar.
-/
noncomputable section
namespace Foundations.Fredholm
open scoped Topology ContDiff
open FiniteDeterminant HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Scalar absorption into the determinant parameter, also for scalar zero. -/
theorem finiteValue_smul (A : NuclearMap H H) (hA : IsFiniteRank A.toContinuousLinearMap)
    (c z : ℂ) :
    finiteValue (c • A) (finiteRank_smul hA c) z = finiteValue A hA (z * c) := by
  letI := hA
  let S := LinearMap.range A.toContinuousLinearMap.toLinearMap
  have hc : LinearMap.range (c • A.toContinuousLinearMap).toLinearMap ≤ S := by
    rintro y ⟨x, rfl⟩
    exact S.smul_mem c ⟨x, rfl⟩
  change finiteDet (c • A.toContinuousLinearMap) (finiteRank_smul hA c) z =
    finiteDet A.toContinuousLinearMap hA (z * c)
  rw [finiteDet_eq_compression _ _ S hc, finiteDet_eq_compression _ _ S le_rfl]
  simp [compressionDet, smul_smul]

/-- The finite-range determinant is a complex polynomial in its scalar parameter. -/
theorem finiteValue_contDiff (A : NuclearMap H H) (hA : IsFiniteRank A.toContinuousLinearMap) :
    ContDiff ℂ ∞ (finiteValue A hA) := by
  classical
  letI := hA
  let S := LinearMap.range A.toContinuousLinearMap.toLinearMap
  let b := Module.finBasis ℂ S
  unfold finiteValue finiteDet
  simp_rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_id,
    Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

/-- Every finite approximating determinant is entire. -/
theorem finiteValue_differentiable (A : NuclearMap H H) (hA : IsFiniteRank A.toContinuousLinearMap) :
    Differentiable ℂ (finiteValue A hA) :=
  (finiteValue_contDiff A hA).differentiable (by simp)

end Foundations.Fredholm
