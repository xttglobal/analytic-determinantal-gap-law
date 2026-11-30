/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Directional.PolynomialTools

/-! # Directional polynomial of a finite presentation

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The disjoint rank-one
factorization and its principal minors give the entire polynomial path,
without an inverse or a nonsingularity assumption.
-/
noncomputable section
namespace Foundations.FiniteDeterminant.Directional
open scoped BigOperators
open Polynomial HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The disjoint presentation scales only the direction vectors. -/
theorem disjoint_finiteSum (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (t : ℂ) :
    (∑ k : ι ⊕ κ, (Sum.elim φ ψ k).smulRight
      (Sum.elim v (fun j => t • w j) k)) =
      (∑ i, (φ i).smulRight (v i)) + t • ∑ j, (ψ j).smulRight (w j) := by
  rw [Fintype.sum_sum_type]
  congr 1
  ext x
  simp [Finset.smul_sum, smul_smul, mul_comm]

/-- The coefficient of a principal minor before scaling the direction vectors. -/
def principalCoefficient (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z : ℂ) (s : Finset (ι ⊕ κ)) : ℂ :=
  (Matrix.of (fun i j : s => z * Sum.elim φ ψ i (Sum.elim v w j))).det

/-- Polynomial whose power records exactly the selected direction indices. -/
def finitePolynomial (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z : ℂ) : ℂ[X] :=
  ∑ s : Finset (ι ⊕ κ), C (principalCoefficient φ v ψ w z s) * X ^ s.toRight.card

/-- Each principal minor gains one factor of `t` for every direction index. -/
theorem scaled_principal (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z t : ℂ) (s : Finset (ι ⊕ κ)) :
    (Matrix.of (fun i j : s => z * Sum.elim φ ψ i
      (Sum.elim v (fun j => t • w j) j))).det =
      principalCoefficient φ v ψ w z s * t ^ s.toRight.card := by
  have hm : Matrix.of (fun i j : s => z * Sum.elim φ ψ i
      (Sum.elim v (fun j => t • w j) j)) =
      Matrix.of (fun i j : s => (Sum.elim (fun _ : ι => 1) (fun _ : κ => t) j) *
        (Matrix.of (fun i j : s => z * Sum.elim φ ψ i (Sum.elim v w j))) i j) := by
    ext i j
    rcases j with ⟨j,hj⟩
    cases j <;> simp [map_smul, smul_eq_mul, mul_left_comm, mul_comm]
  rw [hm, Matrix.det_mul_row, Finset.prod_coe_sort, prod_direction_weight]
  exact mul_comm _ _

/-- The polynomial evaluates to the finite-range determinant along `A+tD`. -/
theorem finiteDet_directional_polynomial (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z t : ℂ) :
    finiteDet ((∑ i, (φ i).smulRight (v i)) + t • ∑ j, (ψ j).smulRight (w j))
      (finiteRank_add (finiteRank_finiteSum φ v) (finiteRank_smul (finiteRank_finiteSum ψ w) t)) z =
      (finitePolynomial φ v ψ w z).eval t := by
  have h := finiteDet_finiteSum (Sum.elim φ ψ) (Sum.elim v (fun j => t • w j)) z
  simp only [disjoint_finiteSum] at h
  rw [h, det_one_add_eq_sum_principal]
  simp only [finitePolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply Finset.sum_congr rfl
  intro s _
  exact scaled_principal φ v ψ w z t s

/-- The linear coefficient contains precisely the minors with one direction index. -/
theorem finitePolynomial_coeff_one (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z : ℂ) :
    (finitePolynomial φ v ψ w z).coeff 1 =
      ∑ s : Finset (ι ⊕ κ), if s.toRight.card = 1 then principalCoefficient φ v ψ w z s else 0 := by
  simp [finitePolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow, eq_comm, mul_ite]

/-- The complex derivative exists at every base, including singular bases. -/
theorem finiteDet_directional_hasDerivAt (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z : ℂ) :
    HasDerivAt (fun t : ℂ =>
      finiteDet ((∑ i, (φ i).smulRight (v i)) + t • ∑ j, (ψ j).smulRight (w j))
        (finiteRank_add (finiteRank_finiteSum φ v) (finiteRank_smul (finiteRank_finiteSum ψ w) t)) z)
      ((finitePolynomial φ v ψ w z).coeff 1) 0 := by
  simp_rw [finiteDet_directional_polynomial]
  simpa [← coeff_zero_eq_eval_zero, coeff_derivative] using (finitePolynomial φ v ψ w z).hasDerivAt 0

end Foundations.FiniteDeterminant.Directional
