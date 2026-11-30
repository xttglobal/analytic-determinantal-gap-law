/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Directional.FiniteBound
import Foundations.Fredholm.GaugeBound
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Fixed finite-space determinant differentiation

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. A fixed basis expresses the
determinant as a finite polynomial in bounded-operator entries.
Its complex Fréchet derivative and joint directional continuity hold at
all operators, including singular `id+zA`.
-/
noncomputable section
namespace Foundations.FiniteDeterminant.Directional
open scoped BigOperators Topology ContDiff
open Filter HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- Determinant in a fixed finite-dimensional ambient space. -/
def ambientDet (z : ℂ) (A : H →L[ℂ] H) : ℂ :=
  LinearMap.det (LinearMap.id + z • A.toLinearMap)

/-- The finite determinant is a smooth complex polynomial at every operator. -/
theorem ambientDet_contDiff (z : ℂ) : ContDiff ℂ ∞ (ambientDet (H := H) z) := by
  classical
  let b := Module.finBasis ℂ H
  have hc (i j : Fin (Module.finrank ℂ H)) :
      ContDiff ℂ ∞ (fun A : H →L[ℂ] H => b.repr (A (b j)) i) := by
    exact (b.coord i).toContinuousLinearMap.contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  unfold ambientDet
  simp_rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_id,
    Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply]
  exact contDiff_const.add (contDiff_const.mul (hc (σ i) i))

/-- Complex Fréchet differentiability in fixed finite dimension. -/
theorem compressionDet_differentiable (z : ℂ) :
    Differentiable ℂ (ambientDet (H := H) z) :=
  (ambientDet_contDiff z).differentiable (by simp)

/-- Evaluation of the derivative on a direction. -/
def ambientDirection (z : ℂ) (A D : H →L[ℂ] H) : ℂ :=
  fderiv ℂ (ambientDet z) A D

/-- The derivative evaluation is jointly continuous in base and direction. -/
theorem compressionDet_direction_continuous (z : ℂ) :
    Continuous (fun p : (H →L[ℂ] H) × (H →L[ℂ] H) => ambientDirection z p.1 p.2) :=
  (ambientDet_contDiff z).continuous_fderiv_apply (by simp)

/-- The derivative of the affine determinant path is the Fréchet evaluation. -/
theorem ambientDet_hasDerivAt (z : ℂ) (A D : H →L[ℂ] H) :
    HasDerivAt (fun t : ℂ => ambientDet z (A + t • D)) (ambientDirection z A D) 0 := by
  have hp : HasDerivAt (fun t : ℂ => A + t • D) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add A
  have h := (compressionDet_differentiable (H := H) z A).hasFDerivAt
  have he : A + (0 : ℂ) • D = A := by simp
  rw [← he] at h
  convert! h.comp_hasDerivAt 0 hp using 1 <;> simp [ambientDirection]

/-- The fixed-space derivative equals the finite-presentation coefficient. -/
theorem ambientDirection_eq_coefficient {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (φ : ι → H →L[ℂ] ℂ) (v : ι → H) (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z : ℂ) :
    ambientDirection z (∑ i, (φ i).smulRight (v i)) (∑ j, (ψ j).smulRight (w j)) =
      (finitePolynomial φ v ψ w z).coeff 1 := by
  have h := finiteDet_directional_hasDerivAt φ v ψ w z
  simp_rw [finiteDet_finiteDimensional] at h
  exact (ambientDet_hasDerivAt z _ _).unique h

/-- The sharp finite mass bound applies to the fixed-space derivative. -/
theorem norm_ambientDirection_finiteSum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (φ : ι → H →L[ℂ] ℂ) (v : ι → H) (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z : ℂ) :
    ‖ambientDirection z (∑ i, (φ i).smulRight (v i)) (∑ j, (ψ j).smulRight (w j))‖ ≤
      ‖z‖ * (∑ j, ‖ψ j‖ * ‖w j‖) * Real.exp (‖z‖ * ∑ i, ‖φ i‖ * ‖v i‖) := by
  rw [ambientDirection_eq_coefficient]
  exact norm_directional_le_finiteMass φ v ψ w z

end Foundations.FiniteDeterminant.Directional
