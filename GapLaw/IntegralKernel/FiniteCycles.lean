/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.L2Series
import Foundations.Fredholm.Construction.Powers
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Topology BigOperators ComplexConjugate InnerProductSpace
namespace GapLaw.IntegralKernel.FiniteCycles
open Foundations Foundations.HilbertTrace Foundations.Fredholm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

lemma postcompose_separated (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (v w : Lp ℂ 2 μ) :
    NuclearMap.postcompose B (L2Kernel.separated v w)=L2Kernel.separated (B v) w := by
  apply NuclearMap.ext
  ext u
  simp [L2Kernel.separated_apply,NuclearMap.postcompose_apply]

omit [DecidableEq ι] in
lemma trace_postcompose (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (v w : ι → Lp ℂ 2 μ) :
    trace (NuclearMap.postcompose B (L2Kernel.finiteOperator v w))=
      ∑ i, inner ℂ (w i) (B (v i)) := by
  rw [L2Kernel.finiteOperator,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [postcompose_separated]
  exact trace_hilbertRankOne _ _

omit [DecidableEq ι] in
lemma trace_product (v w : ι → Lp ℂ 2 μ) (p q : κ → Lp ℂ 2 μ) :
    trace (product (L2Kernel.finiteOperator v w) (L2Kernel.finiteOperator p q))=
      ∑ j, ∑ i, inner ℂ (w i) (p j)*inner ℂ (q j) (v i) := by
  rw [product,trace_postcompose]
  apply Finset.sum_congr rfl
  intro j _
  rw [L2Kernel.finite_apply]
  simp only [inner_sum,inner_smul_right]

omit [DecidableEq ι] in
/-- The second trace-cycle integral of finite L2 kernels,
including empty families, follows from Fubini and the nuclear product. -/
theorem second_cycle [SigmaFinite μ] (v w : ι → Lp ℂ 2 μ) (p q : κ → Lp ℂ 2 μ) :
    trace (product (L2Kernel.finiteOperator v w) (L2Kernel.finiteOperator p q))=
      ∫ z : α × α, L2Kernel.finiteKernel v w z.1 z.2 *
        L2Kernel.finiteKernel p q z.2 z.1 ∂μ.prod μ := by
  classical
  have he : ∀ z : α × α,
      L2Kernel.finiteKernel v w z.1 z.2 * L2Kernel.finiteKernel p q z.2 z.1=
      ∑ j, ∑ i, (v i z.1*conj (q j z.1))*(p j z.2*conj (w i z.2)) := by
    intro z
    simp only [L2Kernel.finiteKernel]
    rw [Finset.mul_sum]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hint (j : κ) (i : ι) : Integrable (fun z : α × α =>
      (v i z.1*conj (q j z.1))*(p j z.2*conj (w i z.2))) (μ.prod μ) :=
    (L2Series.diagonal_integrable (v i) (q j)).mul_prod
      (L2Series.diagonal_integrable (p j) (w i))
  rw [trace_product]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum Finset.univ (fun i _ => hint j i))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun i _ => hint j i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_prod_mul (fun x => v i x*conj (q j x))
    (fun y => p j y*conj (w i y))]
  simp only [← L2Kernel.separated_trace,L2Kernel.separated,trace_nuclearRankOne,innerSL_apply_apply]
  ring

def gram (v w : ι → Lp ℂ 2 μ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j => inner ℂ (w i) (v j))

lemma power_apply_feature (v w : ι → Lp ℂ 2 μ) (n : ℕ) (j : ι) :
    ((L2Kernel.finiteOperator v w).toContinuousLinearMap^n) (v j)=
      ∑ i, (gram v w^n) i j • v i := by
  classical
  induction n with
  | zero => simp [Matrix.one_apply,ite_smul]
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change (L2Kernel.finiteOperator v w).toContinuousLinearMap
      (((L2Kernel.finiteOperator v w).toContinuousLinearMap^n) (v j))=_
    rw [ih,map_sum]
    simp only [map_smul,L2Kernel.finite_apply]
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mul_apply,Finset.sum_smul,gram,Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]

/-- Every positive power of a finite L2 operator has the trace of
its finite Gram matrix power; zero rank and degree one are included. -/
theorem trace_positivePower (v w : ι → Lp ℂ 2 μ) (n : ℕ) :
    trace (positivePower (L2Kernel.finiteOperator v w) n)=
      Matrix.trace (gram v w^(n+1)) := by
  classical
  have he : positivePower (L2Kernel.finiteOperator v w) n=
      NuclearMap.postcompose ((L2Kernel.finiteOperator v w).toContinuousLinearMap^n)
        (L2Kernel.finiteOperator v w) := by
    apply NuclearMap.ext
    rw [positivePower_operator,NuclearMap.postcompose_apply]
    change (L2Kernel.finiteOperator v w).toContinuousLinearMap^(n+1)=
      (L2Kernel.finiteOperator v w).toContinuousLinearMap^n *
        (L2Kernel.finiteOperator v w).toContinuousLinearMap
    rw [pow_succ]
  rw [he,trace_postcompose,pow_succ']
  simp only [power_apply_feature,inner_sum,inner_smul_right,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,gram,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def matrixKernel (v w : ι → Lp ℂ 2 μ) (C : Matrix ι ι ℂ) (x y : α) : ℂ :=
  ∑ i, ∑ j, C i j*(v i x*conj (w j y))

lemma matrixKernel_one (v w : ι → Lp ℂ 2 μ) (x y : α) :
    matrixKernel v w 1 x y=L2Kernel.finiteKernel v w x y := by
  classical
  simp [matrixKernel,L2Kernel.finiteKernel,Matrix.one_apply,ite_mul]

omit [DecidableEq ι] in
lemma matrixKernel_integrable (v w : ι → Lp ℂ 2 μ) (C : Matrix ι ι ℂ) :
    Integrable (fun x => matrixKernel v w C x x) μ := by
  classical
  apply integrable_finsetSum Finset.univ
  intro i _
  apply integrable_finsetSum Finset.univ
  intro j _
  exact (L2Series.diagonal_integrable (v i) (w j)).const_mul (C i j)

omit [DecidableEq ι] in
lemma integral_matrixKernel (v w : ι → Lp ℂ 2 μ) (C : Matrix ι ι ℂ) :
    (∫ x, matrixKernel v w C x x ∂μ)=Matrix.trace (C*gram v w) := by
  classical
  unfold matrixKernel
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum Finset.univ
    (fun j _ => (L2Series.diagonal_integrable (v i) (w j)).const_mul (C i j)))]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ =>
    (L2Series.diagonal_integrable (v i) (w j)).const_mul (C i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  simp only [← L2Kernel.separated_trace,L2Kernel.separated,trace_nuclearRankOne,innerSL_apply_apply,
    gram,Matrix.of_apply]

omit [DecidableEq ι] in
lemma matrixKernel_convolution (v w : ι → Lp ℂ 2 μ) (C : Matrix ι ι ℂ) (x y : α) :
    (∫ z, L2Kernel.finiteKernel v w x z*matrixKernel v w C z y ∂μ)=
      matrixKernel v w (gram v w*C) x y := by
  classical
  have he : ∀ z, L2Kernel.finiteKernel v w x z*matrixKernel v w C z y=
      ∑ i, ∑ j, ∑ k, (C k j*(v i x*conj (w j y)))*(v k z*conj (w i z)) := by
    intro z
    simp only [L2Kernel.finiteKernel,matrixKernel]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hint (i j k : ι) : Integrable (fun z =>
      (C k j*(v i x*conj (w j y)))*(v k z*conj (w i z))) μ :=
    (L2Series.diagonal_integrable (v k) (w i)).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum Finset.univ
    (fun j _ => integrable_finsetSum Finset.univ (fun k _ => hint i j k)))]
  unfold matrixKernel
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ =>
    integrable_finsetSum Finset.univ (fun k _ => hint i j k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => hint i j k)]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul]
  simp only [← L2Kernel.separated_trace,L2Kernel.separated,trace_nuclearRankOne,innerSL_apply_apply,
    gram,Matrix.of_apply]
  ring

/-- Iterated kernel products, starting with one kernel factor. -/
def iterate (μ : Measure α) (K : α → α → ℂ) : ℕ → α → α → ℂ
  | 0 => K
  | n+1 => fun x y => ∫ z, K x z*iterate μ K n z y ∂μ

lemma iterate_finite (v w : ι → Lp ℂ 2 μ) (n : ℕ) (x y : α) :
    iterate μ (L2Kernel.finiteKernel v w) n x y=matrixKernel v w (gram v w^n) x y := by
  classical
  induction n generalizing x y with
  | zero => simpa only [iterate,pow_zero] using (matrixKernel_one v w x y).symm
  | succ n ih =>
    simp_rw [iterate,ih]
    rw [matrixKernel_convolution,pow_succ']

/-- Every finite L2 trace power is its iterated kernel cycle.
This includes the first trace and empty feature families. -/
theorem higher_cycle (v w : ι → Lp ℂ 2 μ) (n : ℕ) :
    Integrable (fun x => iterate μ (L2Kernel.finiteKernel v w) n x x) μ ∧
      trace (positivePower (L2Kernel.finiteOperator v w) n)=
        ∫ x, iterate μ (L2Kernel.finiteKernel v w) n x x ∂μ := by
  simp_rw [iterate_finite]
  constructor
  · exact matrixKernel_integrable v w (gram v w^n)
  · rw [trace_positivePower,integral_matrixKernel,pow_succ]
end GapLaw.IntegralKernel.FiniteCycles
