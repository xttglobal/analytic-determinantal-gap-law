/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.CycleCube
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped BigOperators Topology
namespace GapLaw.IntegralKernel.FredholmTaylor
open Foundations Foundations.Fredholm Foundations.HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Locally uniform convergence holds for every scalar derivative of the
Fredholm determinants of finite-rank nuclear approximations. -/
theorem iterated_deriv_uniform (u : ℕ → NuclearMap H H)
    (huF : ∀ N, IsFiniteRank (u N).toContinuousLinearMap)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedDeriv n (fredholmDet (u N)))
      (iteratedDeriv n (fredholmDet A)) atTop Set.univ := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    have h := finiteRank_tendstoLocallyUniformlyOn_fredholmDet u huF A hu
    have he (N : ℕ) : finiteValue (u N) (huF N)=fredholmDet (u N) :=
      funext (fun z => (fredholmDet_finiteRank (u N) (huF N) z).symm)
    simpa only [he] using h
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hdiff : ∀ N, DifferentiableOn ℂ (iteratedDeriv n (fredholmDet (u N))) Set.univ := by
      intro N
      exact ((fredholmDet_differentiable (u N)).contDiff.differentiable_iteratedDeriv'
        n).differentiableOn
    simpa only [Function.comp_def,iteratedDeriv_succ] using
      ih.deriv (Eventually.of_forall hdiff) isOpen_univ

/-- Pointwise convergence of each Taylor derivative follows from its
locally uniform convergence, at every point of the scalar plane. -/
theorem iterated_deriv_tendsto (u : ℕ → NuclearMap H H)
    (huF : ∀ N, IsFiniteRank (u N).toContinuousLinearMap)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) (n : ℕ) (z : ℂ) :
    Tendsto (fun N => iteratedDeriv n (fredholmDet (u N)) z) atTop
      (𝓝 (iteratedDeriv n (fredholmDet A) z)) :=
  (iterated_deriv_uniform u huF A hu n).tendsto_at (Set.mem_univ z)

/-- The entire Fredholm determinant equals its Taylor series at zero
for every scalar. -/
theorem hasSum (A : NuclearMap H H) (z : ℂ) :
    HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹*iteratedDeriv n (fredholmDet A) 0*z^n)
      (fredholmDet A z) := by
  have h := Complex.hasSum_taylorSeries_of_entire (fredholmDet_differentiable A) 0 z
  have he : (fun n : ℕ => (n.factorial:ℂ)⁻¹*iteratedDeriv n (fredholmDet A) 0*z^n)=
      (fun n : ℕ => (n.factorial:ℂ)⁻¹ • (z-0)^n • iteratedDeriv n (fredholmDet A) 0) := by
    funext n
    simp only [sub_zero,smul_eq_mul]
    ring
  rw [he]
  exact h

/-- The scalar derivative of polynomial evaluation agrees with the
iterated algebraic polynomial derivative at every order. -/
lemma polynomial_iterated_deriv (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z)=(fun z => (Polynomial.derivative^[n] p).eval z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    rw [Polynomial.deriv,Function.iterate_succ_apply']

/-- The factorial coefficient identity is proved from algebraic polynomial
differentiation, including the constant coefficient. -/
lemma polynomial_iterated_deriv_zero (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) 0=(n.factorial:ℂ)*p.coeff n := by
  rw [polynomial_iterated_deriv]
  change (Polynomial.derivative^[n] p).eval 0=_
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
  simp only [Nat.zero_add,Nat.descFactorial_self,nsmul_eq_mul]
end GapLaw.IntegralKernel.FredholmTaylor
