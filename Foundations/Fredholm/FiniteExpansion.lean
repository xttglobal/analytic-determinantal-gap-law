/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.GramBound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Finite determinant expansions and presentation bounds

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The principal-minor expansion and the cross-Gram inequality
give an exponential estimate in the mass of a finite rank-one presentation.
-/
noncomputable section
namespace Foundations.FiniteDeterminant
open scoped BigOperators

/-- Every principal minor occurs once, including the empty minor. -/
theorem det_one_add_eq_sum_principal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) :
    (1 + C).det = ∑ s : Finset ι, (C.submatrix (↑) (↑) : Matrix s s ℂ).det := by
  classical
  let D := (Matrix.detRowAlternating : (ι → ℂ) [⋀^ι]→ₗ[ℂ] ℂ)
  change D ((1 : Matrix ι ι ℂ).row + C.row) = _
  rw [add_comm, D.map_add_univ]
  exact Finset.sum_congr rfl fun s _ => Matrix.det_piecewise_one_eq_submatrix_det C s

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Cross-Gram determinants in an arbitrary finite index type. -/
theorem norm_crossGram_det_le_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → H →L[ℂ] ℂ) (v : ι → H) :
    ‖(Matrix.of (fun i j : ι => φ i (v j))).det‖ ≤ ∏ i, ‖φ i‖ * ‖v i‖ := by
  classical
  let e := (Fintype.equivFin ι).symm
  have hh := norm_crossGram_det_le (φ ∘ e) (v ∘ e)
  rw [show Matrix.of (fun i j => (φ ∘ e) i ((v ∘ e) j)) =
    (Matrix.of (fun i j : ι => φ i (v j))).submatrix e e from rfl,
    Matrix.det_submatrix_equiv_self] at hh
  exact hh.trans_eq (e.prod_comp (fun i : ι => ‖φ i‖ * ‖v i‖))

/-- The principal-minor estimate for a finite rank-one coefficient matrix. -/
theorem norm_det_one_add_crossGram_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → H →L[ℂ] ℂ) (v : ι → H) :
    ‖((1 : Matrix ι ι ℂ) + Matrix.of (fun i j => φ i (v j))).det‖ ≤
      ∏ i, (1 + ‖φ i‖ * ‖v i‖) := by
  classical
  rw [det_one_add_eq_sum_principal]
  calc
    _ ≤ ∑ s : Finset ι,
        ‖((Matrix.of (fun i j : ι => φ i (v j))).submatrix (↑) (↑) : Matrix s s ℂ).det‖ :=
      norm_sum_le _ _
    _ ≤ ∑ s : Finset ι, ∏ i ∈ s, ‖φ i‖ * ‖v i‖ := by
      apply Finset.sum_le_sum
      intro s _
      have hh := norm_crossGram_det_le_fintype (fun i : s => φ i) (fun i : s => v i)
      exact hh.trans_eq (Finset.prod_coe_sort s (fun i : ι => ‖φ i‖ * ‖v i‖))
    _ = _ := by rw [Finset.prod_one_add, Finset.powerset_univ]

/-- The exponential bound depends only on presentation mass. -/
theorem norm_det_one_add_smul_crossGram_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → H →L[ℂ] ℂ) (v : ι → H) (z : ℂ) :
    ‖((1 : Matrix ι ι ℂ) + z • Matrix.of (fun i j => φ i (v j))).det‖ ≤
      Real.exp (‖z‖ * ∑ i, ‖φ i‖ * ‖v i‖) := by
  classical
  have hh := norm_det_one_add_crossGram_le_prod (fun i => z • φ i) v
  have hm : Matrix.of (fun i j => (z • φ i) (v j)) =
      z • Matrix.of (fun i j => φ i (v j)) := by ext i j; rfl
  rw [hm] at hh
  simp only [norm_smul, mul_assoc] at hh
  refine hh.trans ?_
  calc
    _ ≤ ∏ i, Real.exp (‖z‖ * (‖φ i‖ * ‖v i‖)) := by
      apply Finset.prod_le_prod
      · intro i _; positivity
      · intro i _; simpa [add_comm] using Real.add_one_le_exp (‖z‖ * (‖φ i‖ * ‖v i‖))
    _ = _ := by rw [← Real.exp_sum, Finset.mul_sum]

/-- The finite-range determinant of every nuclear prefix has the same bound. -/
theorem norm_finiteDet_truncate_le_exp [CompleteSpace H]
    (p : NuclearSeries H H) (N : ℕ) (z : ℂ) :
    ‖finiteDet (p.truncate N) (p.finiteDimensional_range_truncate N) z‖ ≤
      Real.exp (‖z‖ * ∑ i : Fin N, ‖p.functional i‖ * ‖p.vector i‖) := by
  rw [finiteDet_truncate]
  exact norm_det_one_add_smul_crossGram_le_exp _ _ z

end Foundations.FiniteDeterminant
