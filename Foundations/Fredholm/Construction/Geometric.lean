/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Presentation
import Foundations.Nuclear.Diagonal
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The infinite-rank geometric diagonal determinant

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. The geometric
nuclear series has finite diagonal coefficient matrices. Their
finite products converge uniformly on disks to the constructed determinant.
The standard vectors of complex `ℓ²(ℕ)` give an explicit infinite-rank case.
-/
noncomputable section
namespace Foundations.Fredholm
open scoped BigOperators Topology
open Filter HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The geometric diagonal nuclear operator associated with an orthonormal sequence. -/
def geometricOperator (e : ℕ → H) (he : Orthonormal ℂ e) : NuclearMap H H :=
  ⟨(diagonalSeries e he).operator, (diagonalSeries e he).isNuclear_operator⟩

theorem geometricOperator_infinite_rank (e : ℕ → H) (he : Orthonormal ℂ e) :
    ¬ IsFiniteRank (geometricOperator e he).toContinuousLinearMap :=
  diagonalSeries_infinite_rank e he

/-- The finite presenting matrix is the geometric diagonal matrix. -/
theorem geometric_coefficient_matrix (e : ℕ → H) (he : Orthonormal ℂ e) (N : ℕ) :
    Matrix.of (fun i j : Fin N => (diagonalSeries e he).functional i
      ((diagonalSeries e he).vector j)) =
      Matrix.diagonal (fun i : Fin N => ((2 : ℂ)⁻¹) ^ (i : ℕ)) := by
  ext i j
  simp [diagonalSeries, innerSL_apply_apply, orthonormal_iff_ite.mp he,
    Matrix.diagonal_apply, Fin.ext_iff]
  split_ifs with h
  · rw [h]
  · rfl

/-- Exact finite products for the geometric prefix determinant. -/
theorem geometric_matrix_det (e : ℕ → H) (he : Orthonormal ℂ e) (N : ℕ) (z : ℂ) :
    Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ) + z • Matrix.of (fun i j : Fin N =>
      (diagonalSeries e he).functional i ((diagonalSeries e he).vector j))) =
      ∏ n ∈ Finset.range N, (1 + z * ((2 : ℂ)⁻¹) ^ n) := by
  rw [geometric_coefficient_matrix, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
    Matrix.diagonal_add, Matrix.det_diagonal]
  exact Fin.prod_univ_eq_prod_range (fun n => 1 + z * ((2 : ℂ)⁻¹) ^ n) N

/-- The infinite determinant is the disk-uniform limit of the displayed finite products. -/
theorem geometric_product_tendstoUniformlyOn (e : ℕ → H) (he : Orthonormal ℂ e)
    (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun N z => ∏ n ∈ Finset.range N, (1 + z * ((2 : ℂ)⁻¹) ^ n))
      (fredholmDet (geometricOperator e he)) atTop (Metric.closedBall 0 R) := by
  have h := presentation_tendstoUniformlyOn_fredholmDet (diagonalSeries e he)
    (geometricOperator e he) rfl R hR
  simpa only [geometric_matrix_det] using h

/-- Standard unit vectors in the complex sequence Hilbert space. -/
def standardVector (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 n 1

theorem standardVector_orthonormal : Orthonormal ℂ standardVector := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j
    simp [standardVector, lp.inner_single_left, lp.single_apply]
  · simp [standardVector, lp.inner_single_left, lp.single_apply, h, Ne.symm h]

/-- A concrete infinite-rank nuclear operator on complex `ℓ²(ℕ)`. -/
def standardGeometric : NuclearMap (lp (fun _ : ℕ => ℂ) 2) (lp (fun _ : ℕ => ℂ) 2) :=
  geometricOperator standardVector standardVector_orthonormal

theorem standardGeometric_infinite_rank : ¬ IsFiniteRank standardGeometric.toContinuousLinearMap :=
  geometricOperator_infinite_rank standardVector standardVector_orthonormal

theorem standardGeometric_product_tendstoUniformlyOn (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun N z => ∏ n ∈ Finset.range N, (1 + z * ((2 : ℂ)⁻¹) ^ n))
      (fredholmDet standardGeometric) atTop (Metric.closedBall 0 R) :=
  geometric_product_tendstoUniformlyOn standardVector standardVector_orthonormal R hR

end Foundations.Fredholm
