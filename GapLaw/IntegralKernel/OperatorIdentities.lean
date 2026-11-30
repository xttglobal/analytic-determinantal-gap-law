/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Cyclic
import Foundations.Fredholm.Construction.Multiply

/-! Operator identities for the Fredholm determinant.
Bounded similarity is justified by the cross-space cyclic theorem;
finite correction uses the ordered nuclear product. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open Filter
namespace GapLaw.IntegralKernel.OperatorIdentities
open Foundations Foundations.Fredholm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded conjugate of a nuclear operator. -/
def conjugate (e : H ≃L[ℂ] H) (A : NuclearMap H H) : NuclearMap H H :=
  NuclearMap.postcompose e.toContinuousLinearMap
    (NuclearMap.precompose e.symm.toContinuousLinearMap A)

@[simp] theorem conjugate_apply (e : H ≃L[ℂ] H) (A : NuclearMap H H) (x : H) :
    (conjugate e A).toContinuousLinearMap x = e (A.toContinuousLinearMap (e.symm x)) := rfl

/-- Similarity preserves the determinant at every complex thinning parameter. -/
theorem fredholmDet_conjugate (e : H ≃L[ℂ] H) (A : NuclearMap H H) (z : ℂ) :
    fredholmDet (conjugate e A) z = fredholmDet A z := by
  rw [conjugate, fredholmDet_cyclic]
  congr 1
  apply NuclearMap.ext
  ext x
  simp [ContinuousLinearMap.comp_apply]

/-- A bounded right inverse `R` of `1 + zA` factors the determinant of `A + Δ`
through the correction `RΔ`. No commutativity of the perturbation is required. -/
theorem fredholmDet_add_correction (A Δ : NuclearMap H H) (z : ℂ)
    (R : H →L[ℂ] H)
    (hR : (ContinuousLinearMap.id ℂ H + z • A.toContinuousLinearMap).comp R =
      ContinuousLinearMap.id ℂ H) :
    fredholmDet (A + Δ) z =
      fredholmDet A z * fredholmDet (NuclearMap.postcompose R Δ) z := by
  let B := NuclearMap.postcompose R Δ
  have he : A + B + z • product A B = A + Δ := by
    apply NuclearMap.ext
    ext x
    have hx := DFunLike.congr_fun hR (Δ.toContinuousLinearMap x)
    change R (Δ.toContinuousLinearMap x) +
      z • A.toContinuousLinearMap (R (Δ.toContinuousLinearMap x)) =
      Δ.toContinuousLinearMap x at hx
    change A.toContinuousLinearMap x + R (Δ.toContinuousLinearMap x) +
      z • A.toContinuousLinearMap (R (Δ.toContinuousLinearMap x)) =
      A.toContinuousLinearMap x + Δ.toContinuousLinearMap x
    rw [add_assoc, hx]
  rw [← he]
  exact fredholmDet_multiplicative_scalar A B z

/-- Equality on every bounded comparison passes to any nuclear-norm exhaustion. -/
theorem fredholmDet_eq_of_exhaustion (A B : NuclearMap H H)
    (u v : ℕ → NuclearMap H H)
    (hu : Tendsto u atTop (𝓝 A)) (hv : Tendsto v atTop (𝓝 B))
    (heq : ∀ n z, fredholmDet (u n) z = fredholmDet (v n) z) :
    ∀ z, fredholmDet A z = fredholmDet B z := by
  intro z
  have ha := (continuous_fredholmDet_operator z).tendsto A |>.comp hu
  have hb := (continuous_fredholmDet_operator z).tendsto B |>.comp hv
  exact tendsto_nhds_unique ha (hb.congr' (Eventually.of_forall fun n => (heq n z).symm))

/-- Finite determinant correction for a finite coefficient-space
factorization. This covers zero rank and singular bases; the perturbation need not
commute with the reference operator. -/
theorem fredholmDet_finite_correction {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A Δ : NuclearMap H H) (z : ℂ)
    (R : H →L[ℂ] H)
    (hR : (ContinuousLinearMap.id ℂ H + z • A.toContinuousLinearMap).comp R =
      ContinuousLinearMap.id ℂ H)
    (U : V →ₗ[ℂ] H) (B : H →ₗ[ℂ] V)
    (hΔ : Δ.toContinuousLinearMap.toLinearMap = U.comp B) :
    fredholmDet (A + Δ) z = fredholmDet A z *
      LinearMap.det (LinearMap.id + z • B.comp (R.toLinearMap.comp U)) := by
  rw [fredholmDet_add_correction A Δ z R hR]
  have hf : (NuclearMap.postcompose R Δ).toContinuousLinearMap.toLinearMap =
      (R.toLinearMap.comp U).comp B := by
    change R.toLinearMap.comp Δ.toContinuousLinearMap.toLinearMap = _
    rw [hΔ, LinearMap.comp_assoc]
  have hfin := finiteRank_of_factorization
    (NuclearMap.postcompose R Δ).toContinuousLinearMap (R.toLinearMap.comp U) B hf
  rw [fredholmDet_finiteRank _ hfin]
  congr 1
  exact FiniteDeterminant.finiteDet_eq_factorization _ hfin _ _ hf z

end GapLaw.IntegralKernel.OperatorIdentities
