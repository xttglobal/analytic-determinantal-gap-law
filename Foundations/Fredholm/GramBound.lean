/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.FiniteRank
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Dimension-independent Hilbert determinant bounds

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Gram–Schmidt and unitary change of basis give the complex
Hadamard bound, including dependent vector families and dimension zero.
-/
noncomputable section
set_option maxRecDepth 2048
namespace Foundations.FiniteDeterminant
open scoped BigOperators
open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex Hadamard inequality in any finite orthonormal coordinates. -/
theorem norm_basis_det_le_prod_norm [FiniteDimensional ℂ H] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ H) (v : Fin n → H) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  classical
  have hdim : Module.finrank ℂ H = Fintype.card (Fin n) := Module.finrank_eq_card_basis b.toBasis
  let e : OrthonormalBasis (Fin n) ℂ H := gramSchmidtOrthonormalBasis hdim v
  have he : e.toBasis.det v = ∏ i, inner ℂ (e i) (v i) :=
    gramSchmidtOrthonormalBasis_det hdim v
  have hb := congrArg (fun f : H [⋀^Fin n]→ₗ[ℂ] ℂ => f v)
    (b.toBasis.det.eq_smul_basis_det e.toBasis)
  rw [hb]
  change ‖b.toBasis.det e * e.toBasis.det v‖ ≤ _
  rw [norm_mul, b.det_to_matrix_orthonormalBasis e, one_mul, he, norm_prod]
  apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
  intro i _
  simpa using norm_inner_le_norm (e i) (v i)

/-- Cross-Gram determinant bound with no factor depending on the family size. -/
theorem norm_crossGram_det_le {n : ℕ} (φ : Fin n → H →L[ℂ] ℂ) (v : Fin n → H) :
    ‖(Matrix.of (fun i j : Fin n => φ i (v j))).det‖ ≤ ∏ i, ‖φ i‖ * ‖v i‖ := by
  classical
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => φ i (v j))
  by_cases hz : C.det = 0
  · rw [show (Matrix.of (fun i j : Fin n => φ i (v j))).det = C.det from rfl, hz, norm_zero]
    exact Finset.prod_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hv : LinearIndependent ℂ v := by
    let L : H →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi (fun i => (φ i).toLinearMap)
    apply LinearIndependent.of_comp L
    convert Matrix.linearIndependent_cols_of_det_ne_zero hz using 1 <;> rfl
  let S := Submodule.span ℂ (Set.range v)
  letI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hdim : Module.finrank ℂ S = n := by simpa [S] using finrank_span_eq_card hv
  let b : OrthonormalBasis (Fin n) ℂ S := (stdOrthonormalBasis ℂ S).reindex (finCongr hdim)
  let ψ : Fin n → S →L[ℂ] ℂ := fun i => (φ i).comp S.subtypeL
  let u : Fin n → S := fun i => (InnerProductSpace.toDual ℂ S).symm (ψ i)
  let w : Fin n → S := fun i => ⟨v i, Submodule.subset_span ⟨i,rfl⟩⟩
  have hu (i : Fin n) : ‖u i‖ ≤ ‖φ i‖ := by
    rw [show ‖u i‖ = ‖ψ i‖ from (InnerProductSpace.toDual ℂ S).symm.norm_map (ψ i)]
    exact ((φ i).opNorm_comp_le S.subtypeL).trans
      (by simpa using mul_le_mul_of_nonneg_left S.norm_subtypeL_le (norm_nonneg (φ i)))
  have hC : C = (b.toBasis.toMatrix u).conjTranspose * b.toBasis.toMatrix w := by
    ext i j
    simp only [C, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Module.Basis.toMatrix_apply, b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    have hh := b.sum_inner_mul_inner (u i) (w j)
    have hc (x : Fin n) : star (inner ℂ (b x) (u i)) = inner ℂ (u i) (b x) :=
      inner_conj_symm (u i) (b x)
    simp_rw [hc]
    rw [hh]
    exact (InnerProductSpace.toDual_symm_apply (x := w j) (y := ψ i)).symm
  change ‖C.det‖ ≤ _
  rw [hC, Matrix.det_mul, norm_mul, Matrix.det_conjTranspose, norm_star]
  have hU := norm_basis_det_le_prod_norm b u
  have hV := norm_basis_det_le_prod_norm b w
  change ‖b.toBasis.det u‖ * ‖b.toBasis.det w‖ ≤ _
  calc
    _ ≤ (∏ i, ‖u i‖) * ∏ i, ‖w i‖ :=
      mul_le_mul hU hV (norm_nonneg _) (Finset.prod_nonneg (fun i _ => norm_nonneg _))
    _ = ∏ i, ‖u i‖ * ‖w i‖ := (Finset.prod_mul_distrib).symm
    _ ≤ _ := Finset.prod_le_prod (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i _ => mul_le_mul_of_nonneg_right (hu i) (norm_nonneg (v i)))

end Foundations.FiniteDeterminant
