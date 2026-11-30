/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Product

/-! # Finite-range determinant multiplicativity

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The sum of the two
ranges is finite and invariant; its compressions multiply exactly.
-/
noncomputable section
namespace Foundations.Fredholm
open HilbertTrace FiniteDeterminant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal compression of an operator. -/
def compression (S : Submodule ℂ H) [FiniteDimensional ℂ S] (A : H →L[ℂ] H) : S →ₗ[ℂ] S :=
  (S.orthogonalProjectionOnto.comp (A.comp S.subtypeL)).toLinearMap

/-- Composition is exact when the intermediate range belongs to the subspace. -/
theorem compression_comp (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A B : H →L[ℂ] H) (hB : LinearMap.range B.toLinearMap ≤ S) :
    compression S (A.comp B) = (compression S A).comp (compression S B) := by
  ext x
  change (S.orthogonalProjectionOnto (A (B x)) : H) =
    (S.orthogonalProjectionOnto (A (S.orthogonalProjectionOnto (B x))))
  have hp : (S.orthogonalProjectionOnto (B x) : H) = B x :=
    S.starProjection_eq_self_iff.mpr (hB ⟨x, rfl⟩)
  rw [hp]

/-- Finite-dimensional multiplicativity on a common containing subspace. -/
theorem compressionDet_multiplicative (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A B : H →L[ℂ] H) (hB : LinearMap.range B.toLinearMap ≤ S) :
    compressionDet S (A + B + A.comp B) 1 = compressionDet S A 1 * compressionDet S B 1 := by
  have hadd : compression S (A + B + A.comp B) =
      compression S A + compression S B + (compression S A).comp (compression S B) := by
    rw [← compression_comp S A B hB]
    ext x
    simp [compression]
  change LinearMap.det (LinearMap.id + (1 : ℂ) • compression S (A + B + A.comp B)) =
    LinearMap.det (LinearMap.id + (1 : ℂ) • compression S A) *
      LinearMap.det (LinearMap.id + (1 : ℂ) • compression S B)
  simp only [one_smul, hadd]
  have he : LinearMap.id + (compression S A + compression S B +
      (compression S A).comp (compression S B)) =
      (LinearMap.id + compression S A).comp (LinearMap.id + compression S B) := by
    ext x
    simp
    abel
  rw [he, LinearMap.det_comp]

/-- Multiplicativity for the finite-range determinant without commutation. -/
theorem finiteValue_multiplicative (A B : NuclearMap H H)
    (hA : IsFiniteRank A.toContinuousLinearMap) (hB : IsFiniteRank B.toContinuousLinearMap) :
    finiteValue (A + B + product A B) (finiteRank_add (finiteRank_add hA hB)
      (finiteRank_product A B hA)) 1 = finiteValue A hA 1 * finiteValue B hB 1 := by
  letI := hA
  letI := hB
  let S : Submodule ℂ H := LinearMap.range A.toContinuousLinearMap.toLinearMap ⊔
    LinearMap.range B.toContinuousLinearMap.toLinearMap
  have ha : LinearMap.range A.toContinuousLinearMap.toLinearMap ≤ S := le_sup_left
  have hb : LinearMap.range B.toContinuousLinearMap.toLinearMap ≤ S := le_sup_right
  have hab : LinearMap.range (A + B + product A B).toContinuousLinearMap.toLinearMap ≤ S := by
    rintro y ⟨x, rfl⟩
    exact S.add_mem (S.add_mem (ha ⟨x,rfl⟩) (hb ⟨x,rfl⟩)) (ha ⟨B.toContinuousLinearMap x,rfl⟩)
  unfold finiteValue
  rw [finiteDet_eq_compression _ _ S hab, finiteDet_eq_compression _ _ S ha,
    finiteDet_eq_compression _ _ S hb]
  exact compressionDet_multiplicative S A.toContinuousLinearMap B.toContinuousLinearMap hb

end Foundations.Fredholm
