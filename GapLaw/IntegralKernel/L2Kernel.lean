/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.OperatorIdentities
import Foundations.Trace.Continuous
import Foundations.Fredholm.Construction.Boundary
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace GapLaw.IntegralKernel.L2Kernel
open Foundations Foundations.HilbertTrace Foundations.Fredholm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def separated (v w : Lp ℂ 2 μ) : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  nuclearRankOne (innerSL ℂ w) v

def rankOne (v : Lp ℂ 2 μ) : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) := separated v v

lemma separated_apply (v w u : Lp ℂ 2 μ) :
    (separated v w).toContinuousLinearMap u=(inner ℂ w u) • v := rfl

lemma separated_integrable (v w u : Lp ℂ 2 μ) (x : α) :
    Integrable (fun y => (v x*conj (w y))*u y) μ := by
  have h : Integrable (fun y => conj (w y)*u y) μ := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) w u
  simpa only [mul_assoc] using h.const_mul (v x)

/-- Separated nuclear L2 operators act by their integral kernel.
The pointwise integrand's integrability is proved from the L2 hypotheses. -/
theorem separated_integral (v w u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ((separated v w).toContinuousLinearMap u) x=
      ∫ y, (v x*conj (w y))*u y ∂μ := by
  rw [separated_apply]
  filter_upwards [Lp.coeFn_smul (inner ℂ w u) v] with x hx
  rw [hx]
  change inner ℂ w u*v x=_
  rw [L2.inner_def]
  simp_rw [RCLike.inner_apply']
  have he : (fun y => (v x*conj (w y))*u y)=
      (fun y => v x*(conj (w y)*u y)) := by funext y; ring
  rw [he,integral_const_mul,mul_comm]

/-- The nuclear trace equals the integral of the diagonal. -/
theorem separated_trace (v w : Lp ℂ 2 μ) :
    Foundations.HilbertTrace.trace (separated v w)=∫ x, v x*conj (w x) ∂μ := by
  rw [separated,trace_nuclearRankOne,innerSL_apply_apply,L2.inner_def]
  simp only [RCLike.inner_apply]

/-- Zero and arbitrary complex scalars are retained in the Fredholm law. -/
theorem separated_determinant (v w : Lp ℂ 2 μ) (z : ℂ) :
    fredholmDet (separated v w) z=1+z*(∫ x, v x*conj (w x) ∂μ) := by
  rw [separated,fredholmDet_rankOne,innerSL_apply_apply,L2.inner_def]
  simp only [RCLike.inner_apply]

theorem rankOne_integral (v u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ((rankOne v).toContinuousLinearMap u) x=
      ∫ y, (v x*conj (v y))*u y ∂μ := separated_integral v v u

theorem rankOne_determinant (v : Lp ℂ 2 μ) (z : ℂ) :
    fredholmDet (rankOne v) z=1+z*(‖v‖:ℂ)^2 := by
  rw [rankOne,separated,fredholmDet_rankOne,innerSL_apply_apply,inner_self_eq_norm_sq_to_K]
  rfl

/-- Indicator features give the constant kernel on a measurable set. -/
theorem indicator_apply (s : Set α) (hs : MeasurableSet s) (hμ : μ s≠⊤)
    (u : Lp ℂ 2 μ) :
    (rankOne (indicatorConstLp 2 hs hμ (1:ℂ))).toContinuousLinearMap u=
      (∫ y in s, u y ∂μ) • indicatorConstLp 2 hs hμ (1:ℂ) := by
  rw [rankOne,separated_apply,L2.inner_indicatorConstLp_one]

theorem indicator_determinant (s : Set α) (hs : MeasurableSet s) (hμ : μ s≠⊤) (z : ℂ) :
    fredholmDet (rankOne (indicatorConstLp 2 hs hμ (1:ℂ))) z=1+z*(μ.real s:ℂ) := by
  rw [rankOne,separated,fredholmDet_rankOne,innerSL_apply_apply,
    L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  simp only [Set.inter_self]
  rfl

/-- The constant kernel `1` on an interval of length `t` has Fredholm determinant
`1 - κt`, with equal endpoints and zero thinning covered by the same formula. -/
theorem interval_determinant (a t : ℝ) (ht : 0≤t) (κ : ℂ) :
    fredholmDet (rankOne
      (indicatorConstLp 2 (measurableSet_Ioo : MeasurableSet (Set.Ioo a (a+t)))
        (by simp [Real.volume_Ioo] : volume (Set.Ioo a (a+t))≠⊤) (1:ℂ))) (-κ)=
      1-κ*(t:ℂ) := by
  rw [indicator_determinant]
  simp only [Measure.real,Real.volume_Ioo,add_sub_cancel_left,ENNReal.toReal_ofReal ht]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def finiteOperator (v w : ι → Lp ℂ 2 μ) : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  ∑ i, separated (v i) (w i)

def finiteKernel (v w : ι → Lp ℂ 2 μ) (x y : α) : ℂ :=
  ∑ i, v i x*conj (w i y)

omit [DecidableEq ι] in
lemma finite_apply (v w : ι → Lp ℂ 2 μ) (u : Lp ℂ 2 μ) :
    (finiteOperator v w).toContinuousLinearMap u=∑ i, inner ℂ (w i) u • v i := by
  simp [finiteOperator,separated,nuclearRankOne,NuclearMap.toContinuousLinearMap_sum,
    innerSL_apply_apply]

omit [DecidableEq ι] in
/-- Finite separated kernels, including the empty family, define
nuclear integral operators. -/
theorem finite_integral (v w : ι → Lp ℂ 2 μ) (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, ((finiteOperator v w).toContinuousLinearMap u) x=
      ∫ y, finiteKernel v w x y*u y ∂μ := by
  rw [finite_apply]
  have hm : ∀ᵐ x ∂μ, ∀ i, (inner ℂ (w i) u • v i : Lp ℂ 2 μ) x=
      inner ℂ (w i) u*v i x := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [Lp.coeFn_smul (inner ℂ (w i) u) (v i)] with x hx
    simpa only [smul_eq_mul,Pi.smul_apply] using hx
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => inner ℂ (w i) u • v i),hm] with x hx hmx
  rw [hx]
  simp only [Finset.sum_apply,hmx]
  simp only [finiteKernel,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => separated_integrable (v i) (w i) u x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [L2.inner_def]
  simp_rw [RCLike.inner_apply']
  rw [show (fun y => (v i x*conj (w i y))*u y)=
    (fun y => v i x*(conj (w i y)*u y)) by funext y; ring,
    integral_const_mul,mul_comm]

def synthesis (v : ι → Lp ℂ 2 μ) : (ι → ℂ) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z c := by simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,RingHom.id_apply,smul_eq_mul]

def analysis (w : ι → Lp ℂ 2 μ) : Lp ℂ 2 μ →ₗ[ℂ] (ι → ℂ) where
  toFun u i := inner ℂ (w i) u
  map_add' u t := by funext i; simp only [inner_add_right,Pi.add_apply]
  map_smul' z u := by funext i; simp only [inner_smul_right,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

omit [DecidableEq ι] in
/-- The concrete finite L2 family constructs its finite factorization. -/
lemma finite_factorization (v w : ι → Lp ℂ 2 μ) :
    (finiteOperator v w).toContinuousLinearMap.toLinearMap=(synthesis v).comp (analysis w) := by
  apply LinearMap.ext
  intro u
  exact finite_apply v w u

lemma resolvent_matrix (v w : ι → Lp ℂ 2 μ) (R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    LinearMap.toMatrix' ((analysis w).comp (R.toLinearMap.comp (synthesis v)))=
      (Matrix.of fun i j => inner ℂ (w i) (R (v j))) := by
  ext i j
  simp [LinearMap.toMatrix'_apply,analysis,synthesis,Pi.single_apply]

/-- Finite L2 kernel corrections give the resolvent matrix,
including zero rank and noncommuting corrections. -/
theorem finite_correction (A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (v w : ι → Lp ℂ 2 μ) (z : ℂ) (R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hR : (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)+z • A.toContinuousLinearMap).comp R=
      ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) :
    fredholmDet (A+finiteOperator v w) z=fredholmDet A z*
      Matrix.det ((1 : Matrix ι ι ℂ)+z • (Matrix.of fun i j => inner ℂ (w i) (R (v j)))) := by
  rw [OperatorIdentities.fredholmDet_finite_correction A (finiteOperator v w) z R hR
    (synthesis v) (analysis w) (finite_factorization v w),
    ← LinearMap.det_toMatrix']
  congr 2
  rw [map_add,map_smul,LinearMap.toMatrix'_id,resolvent_matrix]

/-- Finite separated kernel determinants reduce to the Gram
matrix. -/
theorem finite_determinant (v w : ι → Lp ℂ 2 μ) (z : ℂ) :
    fredholmDet (finiteOperator v w) z=
      Matrix.det ((1 : Matrix ι ι ℂ)+z • (Matrix.of fun i j => inner ℂ (w i) (v j))) := by
  have h := finite_correction (0 : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ)) v w z
    (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) (by simp)
  simpa only [zero_add,fredholmDet_zero,one_mul,ContinuousLinearMap.id_apply] using h
end GapLaw.IntegralKernel.L2Kernel
