/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.FiniteCycles
import Mathlib.MeasureTheory.Integral.Pi
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace GapLaw.IntegralKernel.Andreief
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fubini for a determinant with one independent integration
coordinate in each column, including zero columns. -/
theorem determinant_integral_columns (f : ι → ι → α → ℂ)
    (hf : ∀ i j, Integrable (f i j) μ) :
    Integrable (fun x : ι → α => Matrix.det (Matrix.of (fun i j => f i j (x j))))
      (Measure.pi (fun _ : ι => μ)) ∧
    (∫ x : ι → α, Matrix.det (Matrix.of (fun i j => f i j (x j)))
      ∂Measure.pi (fun _ : ι => μ))=
      Matrix.det (Matrix.of (fun i j => ∫ x, f i j x ∂μ)) := by
  classical
  have hi (σ : Equiv.Perm ι) : Integrable (fun x : ι → α =>
      ((Equiv.Perm.sign σ : ℤ):ℂ)*∏ i, f (σ i) i (x i)) (Measure.pi (fun _ : ι => μ)) :=
    (Integrable.fintype_prod (fun i => hf (σ i) i)).const_mul _
  constructor
  · simp_rw [Matrix.det_apply',Matrix.of_apply]
    exact integrable_finsetSum Finset.univ (fun σ _ => hi σ)
  · simp_rw [Matrix.det_apply',Matrix.of_apply]
    rw [integral_finsetSum _ (fun σ _ => hi σ)]
    apply Finset.sum_congr rfl
    intro σ _
    rw [integral_const_mul,integral_fintype_prod_eq_prod]

/-- The product of finite L2 feature determinants is integrable on the
finite product measure; each permutation term uses L2 product integrability. -/
lemma determinant_product_integrable (v w : ι → Lp ℂ 2 μ) :
    Integrable (fun x : ι → α =>
      Matrix.det (Matrix.of (fun i j => conj (w i (x j))))*
        Matrix.det (Matrix.of (fun i j => v i (x j))))
      (Measure.pi (fun _ : ι => μ)) := by
  classical
  have he (x : ι → α) :
      Matrix.det (Matrix.of (fun i j => conj (w i (x j))))*
        Matrix.det (Matrix.of (fun i j => v i (x j)))=
      ∑ τ : Equiv.Perm ι, ∑ σ : Equiv.Perm ι,
        (((Equiv.Perm.sign τ : ℤ):ℂ)*((Equiv.Perm.sign σ : ℤ):ℂ))*
          ∏ i, v (τ i) (x i)*conj (w (σ i) (x i)) := by
    simp only [Matrix.det_apply',Matrix.of_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [he]
  apply integrable_finsetSum Finset.univ
  intro τ _
  apply integrable_finsetSum Finset.univ
  intro σ _
  exact (Integrable.fintype_prod (fun i => L2Series.diagonal_integrable (v (τ i)) (w (σ i)))).const_mul _

/-- The finite Andreief identity follows from permutation expansion and
finite-product Fubini, with L2 Gram entries. -/
theorem identity (v w : ι → Lp ℂ 2 μ) :
    (∫ x : ι → α,
      Matrix.det (Matrix.of (fun i j => conj (w i (x j))))*
        Matrix.det (Matrix.of (fun i j => v i (x j)))
      ∂Measure.pi (fun _ : ι => μ))=
      ((Fintype.card ι).factorial:ℂ)*Matrix.det (FiniteCycles.gram v w) := by
  classical
  have he (x : ι → α) :
      Matrix.det (Matrix.of (fun i j => conj (w i (x j))))*
        Matrix.det (Matrix.of (fun i j => v i (x j)))=
      ∑ τ : Equiv.Perm ι, ∑ σ : Equiv.Perm ι,
        (((Equiv.Perm.sign τ : ℤ):ℂ)*((Equiv.Perm.sign σ : ℤ):ℂ))*
          ∏ i, v (τ i) (x i)*conj (w (σ i) (x i)) := by
    simp only [Matrix.det_apply',Matrix.of_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_mul_distrib]
    ring
  have hi (τ σ : Equiv.Perm ι) : Integrable (fun x : ι → α =>
      (((Equiv.Perm.sign τ : ℤ):ℂ)*((Equiv.Perm.sign σ : ℤ):ℂ))*
        ∏ i, v (τ i) (x i)*conj (w (σ i) (x i))) (Measure.pi (fun _ : ι => μ)) :=
    (Integrable.fintype_prod (fun i => L2Series.diagonal_integrable (v (τ i)) (w (σ i)))).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun τ _ => integrable_finsetSum Finset.univ (fun σ _ => hi τ σ))]
  have hg (i j : ι) : (∫ x, v j x*conj (w i x) ∂μ)=inner ℂ (w i) (v j) := by
    simp only [←L2Kernel.separated_trace,
      L2Kernel.separated,Foundations.HilbertTrace.trace_nuclearRankOne,
      innerSL_apply_apply]
  have hterm (τ : Equiv.Perm ι) :
      (∫ x : ι → α, ∑ σ : Equiv.Perm ι,
        (((Equiv.Perm.sign τ : ℤ):ℂ)*((Equiv.Perm.sign σ : ℤ):ℂ))*
          ∏ i, v (τ i) (x i)*conj (w (σ i) (x i)) ∂Measure.pi (fun _ : ι => μ))=
      Matrix.det (FiniteCycles.gram v w) := by
    rw [integral_finsetSum _ (fun σ _ => hi τ σ)]
    have heq (σ : Equiv.Perm ι) :
        (∫ x : ι → α, (((Equiv.Perm.sign τ : ℤ):ℂ)*((Equiv.Perm.sign σ : ℤ):ℂ))*
          ∏ i, v (τ i) (x i)*conj (w (σ i) (x i)) ∂Measure.pi (fun _ : ι => μ))=
        ((Equiv.Perm.sign τ : ℤ):ℂ)*
          (((Equiv.Perm.sign σ : ℤ):ℂ)*∏ i, inner ℂ (w (σ i)) (v (τ i))) := by
      rw [integral_const_mul]
      have hp := integral_fintype_prod_eq_prod (μ:=fun _ : ι => μ)
        (fun i z => v (τ i) z*conj (w (σ i) z))
      rw [hp]
      simp only [hg,mul_assoc]
    simp_rw [heq]
    rw [←Finset.mul_sum]
    have hd := Matrix.det_apply' ((FiniteCycles.gram v w).submatrix id τ)
    simp only [Matrix.submatrix_apply,id_eq,FiniteCycles.gram,Matrix.of_apply] at hd
    rw [←hd,Matrix.det_permute']
    have hs : (((Equiv.Perm.sign τ : ℤ):ℂ)*((Equiv.Perm.sign τ : ℤ):ℂ))=1 := by
      have hu : (Equiv.Perm.sign τ : ℤ)*(Equiv.Perm.sign τ : ℤ)=1 := by
        simpa only [Units.val_mul,Units.val_one] using
          congrArg (fun u : ℤˣ => (u:ℤ)) (Int.units_mul_self (Equiv.Perm.sign τ))
      exact_mod_cast hu
    rw [←mul_assoc,hs,one_mul]
    rfl
  simp_rw [hterm]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_perm]
variable {η : Type*} [Fintype η] [DecidableEq η]

omit [SigmaFinite μ] [DecidableEq ι] in
/-- Finite kernel determinants expand over all feature selections by
multilinearity, before removing repeated feature rows. -/
lemma kernel_determinant_expansion (v w : ι → Lp ℂ 2 μ) (x : η → α) :
    Matrix.det (Matrix.of (fun a b : η => L2Kernel.finiteKernel v w (x a) (x b)))=
      ∑ p : η → ι, (∏ a, v (p a) (x a))*
        Matrix.det (Matrix.of (fun a b : η => conj (w (p a) (x b)))) := by
  classical
  let D := (Matrix.detRowAlternating : (η → ℂ) [⋀^η]→ₗ[ℂ] ℂ)
  have he : Matrix.of (fun a b : η => L2Kernel.finiteKernel v w (x a) (x b))=
      (fun a => ∑ i : ι, v i (x a) • (fun b : η => conj (w i (x b)))) := by
    ext a b
    simp only [Matrix.of_apply,L2Kernel.finiteKernel,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  change D.toMultilinearMap (fun a => ∑ i : ι, v i (x a) • (fun b : η => conj (w i (x b))))=_
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro p _
  change Matrix.det (Matrix.of (fun a b : η => v (p a) (x a)*conj (w (p a) (x b))))=_
  exact Matrix.det_mul_column _ _

omit [Fintype ι] [DecidableEq ι] in
/-- A selected feature block has its Gram minor as its integral;
all feature-pair products are integrable by the L2 product theorem. -/
lemma selected_integral (v w : ι → Lp ℂ 2 μ) (p : η → ι) :
    Integrable (fun x : η → α => (∏ a, v (p a) (x a))*
      Matrix.det (Matrix.of (fun a b : η => conj (w (p a) (x b)))))
      (Measure.pi (fun _ : η => μ)) ∧
    (∫ x : η → α, (∏ a, v (p a) (x a))*
      Matrix.det (Matrix.of (fun a b : η => conj (w (p a) (x b))))
      ∂Measure.pi (fun _ : η => μ))=
        Matrix.det ((FiniteCycles.gram v w).submatrix p p) := by
  have h := determinant_integral_columns
    (fun a b z => v (p b) z*conj (w (p a) z))
    (fun a b => L2Series.diagonal_integrable (v (p b)) (w (p a)))
  have he (x : η → α) :
      Matrix.det (Matrix.of (fun a b : η => v (p b) (x b)*conj (w (p a) (x b))))=
      (∏ a, v (p a) (x a))*Matrix.det (Matrix.of (fun a b : η => conj (w (p a) (x b)))) :=
    Matrix.det_mul_row _ _
  simp_rw [he] at h
  have hg : Matrix.of (fun a b : η => ∫ z, v (p b) z*conj (w (p a) z) ∂μ)=
      (FiniteCycles.gram v w).submatrix p p := by
    ext a b
    simp only [Matrix.of_apply,Matrix.submatrix_apply,FiniteCycles.gram,
      ←L2Kernel.separated_trace,L2Kernel.separated,
      Foundations.HilbertTrace.trace_nuclearRankOne,innerSL_apply_apply]
  rw [hg] at h
  exact h

omit [DecidableEq ι] in
/-- Every finite kernel minor integral is the finite sum of selected
Gram minors. The zero-coordinate case is included by product Fubini. -/
theorem kernel_minor_integral (v w : ι → Lp ℂ 2 μ) :
    Integrable (fun x : η → α => Matrix.det
      (Matrix.of (fun a b : η => L2Kernel.finiteKernel v w (x a) (x b))))
      (Measure.pi (fun _ : η => μ)) ∧
    (∫ x : η → α, Matrix.det
      (Matrix.of (fun a b : η => L2Kernel.finiteKernel v w (x a) (x b)))
      ∂Measure.pi (fun _ : η => μ))=
      ∑ p : η → ι, Matrix.det ((FiniteCycles.gram v w).submatrix p p) := by
  classical
  simp_rw [kernel_determinant_expansion]
  constructor
  · exact integrable_finsetSum Finset.univ (fun p _ => (selected_integral v w p).1)
  · rw [integral_finsetSum _ (fun p _ => (selected_integral v w p).1)]
    exact Finset.sum_congr rfl (fun p _ => (selected_integral v w p).2)
end GapLaw.IntegralKernel.Andreief
