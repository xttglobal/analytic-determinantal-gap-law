/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Directional.FinitePolynomial

/-! # Sharp finite-presentation directional determinant bound

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Cross-Gram bounds applied to
exactly the minors with one direction index give the product estimate,
and hence its dimension-independent exponential consequence.
-/
noncomputable section
namespace Foundations.FiniteDeterminant.Directional
open scoped BigOperators
open Polynomial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The minor obeys its restricted-family cross-Gram estimate. -/
theorem norm_principalCoefficient_le (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z : ℂ) (s : Finset (ι ⊕ κ)) :
    ‖principalCoefficient φ v ψ w z s‖ ≤
      ∏ k ∈ s, Sum.elim (fun i => ‖z‖ * (‖φ i‖ * ‖v i‖))
        (fun j => ‖z‖ * (‖ψ j‖ * ‖w j‖)) k := by
  have h := norm_crossGram_det_le_fintype
    (fun i : s => z • Sum.elim φ ψ i) (fun j : s => Sum.elim v w j)
  change ‖principalCoefficient φ v ψ w z s‖ ≤ _ at h
  apply h.trans_eq
  rw [Finset.prod_coe_sort s (fun k => ‖z • Sum.elim φ ψ k‖ * ‖Sum.elim v w k‖)]
  apply Finset.prod_congr rfl
  intro k _
  cases k <;> simp [norm_smul, mul_assoc]

/-- Sharp derivative product bound for arbitrary finite presentations. -/
theorem norm_directional_le_finiteProduct (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z : ℂ) :
    ‖(finitePolynomial φ v ψ w z).coeff 1‖ ≤
      ‖z‖ * (∑ j, ‖ψ j‖ * ‖w j‖) * ∏ i, (1 + ‖z‖ * (‖φ i‖ * ‖v i‖)) := by
  rw [finitePolynomial_coeff_one]
  calc
    _ ≤ ∑ s : Finset (ι ⊕ κ),
        ‖if s.toRight.card = 1 then principalCoefficient φ v ψ w z s else 0‖ := norm_sum_le _ _
    _ ≤ ∑ s : Finset (ι ⊕ κ), if s.toRight.card = 1 then
        ∏ k ∈ s, Sum.elim (fun i => ‖z‖ * (‖φ i‖ * ‖v i‖))
          (fun j => ‖z‖ * (‖ψ j‖ * ‖w j‖)) k else 0 := by
      apply Finset.sum_le_sum
      intro s _
      split_ifs
      · exact norm_principalCoefficient_le φ v ψ w z s
      · simp
    _ = _ := by rw [singleton_direction_majorant, ← Finset.mul_sum]

/-- Exponential form of the sharp directional bound, with no positive-mass assumption. -/
theorem norm_directional_le_finiteMass (φ : ι → H →L[ℂ] ℂ) (v : ι → H)
    (ψ : κ → H →L[ℂ] ℂ) (w : κ → H) (z : ℂ) :
    ‖(finitePolynomial φ v ψ w z).coeff 1‖ ≤
      ‖z‖ * (∑ j, ‖ψ j‖ * ‖w j‖) * Real.exp (‖z‖ * ∑ i, ‖φ i‖ * ‖v i‖) := by
  apply (norm_directional_le_finiteProduct φ v ψ w z).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ i, Real.exp (‖z‖ * (‖φ i‖ * ‖v i‖)) := by
      apply Finset.prod_le_prod (fun i _ => by positivity)
      intro i _
      simpa [add_comm] using Real.add_one_le_exp (‖z‖ * (‖φ i‖ * ‖v i‖))
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

end Foundations.FiniteDeterminant.Directional
