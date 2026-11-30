/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.MinorCounting
import GapLaw.IntegralKernel.FredholmTaylor
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace GapLaw.IntegralKernel.FredholmMinorFinite
open Foundations Foundations.Fredholm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gramPolynomial (v w : ι → Lp ℂ 2 μ) : Polynomial ℂ :=
  Matrix.det (1+(Polynomial.X : Polynomial ℂ) •
    (FiniteCycles.gram v w).map Polynomial.C)

/-- Evaluation of the Gram determinant polynomial is the finite
Fredholm determinant. -/
lemma finite_determinant_eval (v w : ι → Lp ℂ 2 μ) (z : ℂ) :
    fredholmDet (L2Kernel.finiteOperator v w) z=(gramPolynomial v w).eval z := by
  have he : (1+(Polynomial.X : Polynomial ℂ) •
      (FiniteCycles.gram v w).map Polynomial.C).map (Polynomial.evalRingHom z)=
      1+z • (FiniteCycles.gram v w) := by
    ext i j
    by_cases hij : i=j <;>
      simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
        smul_eq_mul,Polynomial.coe_evalRingHom,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,hij,ite_true,ite_false,
        Polynomial.eval_one,Polynomial.eval_zero] <;> ring
  have hd := RingHom.map_det (Polynomial.evalRingHom z)
    (1+(Polynomial.X : Polynomial ℂ) • (FiniteCycles.gram v w).map Polynomial.C)
  change (gramPolynomial v w).eval z=Matrix.det
    ((1+(Polynomial.X : Polynomial ℂ) • (FiniteCycles.gram v w).map Polynomial.C).map
      (Polynomial.evalRingHom z)) at hd
  rw [he] at hd
  exact (L2Kernel.finite_determinant v w z).trans hd.symm

/-- Every scalar derivative at zero equals the finite kernel minor
integral, including order zero and finite rank smaller than the minor size. -/
theorem finite_derivative_minor [SigmaFinite μ] (v w : ι → Lp ℂ 2 μ) (n : ℕ) :
    Integrable (fun x : Fin n → α => Matrix.det
      (Matrix.of (fun a b : Fin n => L2Kernel.finiteKernel v w (x a) (x b))))
      (Measure.pi (fun _ : Fin n => μ)) ∧
    iteratedDeriv n (fredholmDet (L2Kernel.finiteOperator v w)) 0=
      ∫ x : Fin n → α, Matrix.det
        (Matrix.of (fun a b : Fin n => L2Kernel.finiteKernel v w (x a) (x b)))
          ∂Measure.pi (fun _ : Fin n => μ) := by
  obtain ⟨hi,he⟩ := MinorCounting.kernel_minor_coefficient v w n
  refine ⟨hi,?_⟩
  have hf : fredholmDet (L2Kernel.finiteOperator v w)=(fun z => (gramPolynomial v w).eval z) :=
    funext (finite_determinant_eval v w)
  rw [hf,FredholmTaylor.polynomial_iterated_deriv_zero]
  exact he.symm
end GapLaw.IntegralKernel.FredholmMinorFinite
