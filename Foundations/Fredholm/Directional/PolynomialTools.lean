/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.FinitePresentation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Sum

/-! # The coefficient with exactly one direction index

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. A disjoint finite presentation
assigns weight one to base indices and the polynomial variable to direction
indices. Its linear coefficient selects exactly one direction index.
-/
noncomputable section
namespace Foundations.FiniteDeterminant.Directional
open scoped BigOperators
open Polynomial
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The direction count is the cardinality of the right part of the subset. -/
theorem prod_direction_weight {R : Type*} [CommMonoid R]
    (s : Finset (ι ⊕ κ)) (t : R) :
    (∏ k ∈ s, Sum.elim (fun _ : ι => 1) (fun _ : κ => t) k) = t ^ s.toRight.card := by
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp

/-- Finite product expansion retaining the exact number of direction indices. -/
theorem weighted_subset_polynomial {R : Type*} [CommSemiring R]
    (a : ι → R) (b : κ → R) :
    (∏ i, (1 + C (a i))) * (∏ j, (1 + C (b j) * X)) =
      ∑ s : Finset (ι ⊕ κ), C (∏ k ∈ s, Sum.elim a b k) * X ^ s.toRight.card := by
  classical
  have hs := Fintype.prod_sum_type (f := Sum.elim (fun i => 1 + C (a i))
    (fun j => 1 + C (b j) * X))
  simp only [Sum.elim_inl, Sum.elim_inr] at hs
  rw [← hs]
  have he : (fun k : ι ⊕ κ => Sum.elim (fun i => 1 + C (a i))
      (fun j => 1 + C (b j) * X) k) =
      (fun k => 1 + C (Sum.elim a b k) *
        Sum.elim (fun _ : ι => 1) (fun _ : κ => X) k) := by
    funext k; cases k <;> simp
  rw [he, Finset.prod_one_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_mul_distrib, ← map_prod, prod_direction_weight]

theorem coeff_prod_linear_zero {R : Type*} [CommSemiring R]
    (s : Finset κ) (b : κ → R) :
    (∏ j ∈ s, (1 + C (b j) * X)).coeff 0 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, mul_coeff_zero, ih]
    simp

theorem coeff_prod_linear_one {R : Type*} [CommSemiring R]
    (s : Finset κ) (b : κ → R) :
    (∏ j ∈ s, (1 + C (b j) * X)).coeff 1 = ∑ j ∈ s, b j := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, mul_coeff_one, coeff_prod_linear_zero, ih]
    simp [Finset.sum_insert hj, add_comm, coeff_one]

/-- Summing all minors with exactly one direction index gives the sharp product majorant. -/
theorem singleton_direction_majorant (a : ι → ℝ) (b : κ → ℝ) :
    (∑ s : Finset (ι ⊕ κ),
      if s.toRight.card = 1 then ∏ k ∈ s, Sum.elim a b k else 0) =
      (∑ j, b j) * ∏ i, (1 + a i) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff 1) (weighted_subset_polynomial a b)
  have hc : (∏ i, (1 + C (a i))) = C (∏ i, (1 + a i)) := by simp
  rw [hc, coeff_C_mul, coeff_prod_linear_one] at h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at h
  simpa [eq_comm, mul_ite, mul_comm] using h.symm

end Foundations.FiniteDeterminant.Directional
