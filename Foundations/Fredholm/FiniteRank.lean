/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Trace.FiniteRank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Determinants on finite-dimensional ranges

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Rectangular Sylvester identity compares finite range and
finite containing-space determinants, including dimension zero.
-/
noncomputable section
namespace Foundations.FiniteDeterminant
open HilbertTrace

/-- Sylvester identity on two finite-dimensional spaces. -/
theorem det_one_add_comp {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (U : V →ₗ[ℂ] W) (B : W →ₗ[ℂ] V) (z : ℂ) :
    LinearMap.det (LinearMap.id + z • B.comp U) =
      LinearMap.det (LinearMap.id + z • U.comp B) := by
  rw [← LinearMap.det_toMatrix (Module.finBasis ℂ V),
    ← LinearMap.det_toMatrix (Module.finBasis ℂ W)]
  simp only [map_add, map_smul, LinearMap.toMatrix_id]
  rw [LinearMap.toMatrix_comp (Module.finBasis ℂ V) (Module.finBasis ℂ W),
    LinearMap.toMatrix_comp (Module.finBasis ℂ W) (Module.finBasis ℂ V)]
  rw [← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The determinant is taken only on the finite-dimensional range. -/
def finiteDet (A : H →L[ℂ] H) (hA : IsFiniteRank A) (z : ℂ) : ℂ :=
  letI := hA
  LinearMap.det (LinearMap.id + z •
    (A.toLinearMap.rangeRestrict.domRestrict (LinearMap.range A.toLinearMap)))

/-- Determinant of a fixed finite orthogonal compression. -/
def compressionDet (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A : H →L[ℂ] H) (z : ℂ) : ℂ :=
  LinearMap.det (LinearMap.id + z •
    (S.orthogonalProjectionOnto.comp (A.comp S.subtypeL)).toLinearMap)

@[simp] theorem finiteDet_at_zero (A : H →L[ℂ] H) (hA : IsFiniteRank A) :
    finiteDet A hA 0 = 1 := by
  letI := hA
  simp [finiteDet]

/-- A containing finite subspace gives the same determinant as the range. -/
theorem finiteDet_eq_compression (A : H →L[ℂ] H) (hA : IsFiniteRank A)
    (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (hS : LinearMap.range A.toLinearMap ≤ S) (z : ℂ) :
    finiteDet A hA z = compressionDet S A z := by
  letI := hA
  let U : LinearMap.range A.toLinearMap →ₗ[ℂ] S := Submodule.inclusion hS
  let B : S →ₗ[ℂ] LinearMap.range A.toLinearMap :=
    A.toLinearMap.rangeRestrict.comp S.subtype
  have hBU : B.comp U =
      A.toLinearMap.rangeRestrict.domRestrict (LinearMap.range A.toLinearMap) := by
    ext x
    rfl
  have hUB : U.comp B =
      (S.orthogonalProjectionOnto.comp (A.comp S.subtypeL)).toLinearMap := by
    ext x
    change (A x : H) = (S.orthogonalProjectionOnto (A x) : H)
    exact (S.starProjection_eq_self_iff.mpr (hS ⟨x,rfl⟩)).symm
  have hh := det_one_add_comp U B z
  rw [hBU,hUB] at hh
  exact hh

/-- Independence of the chosen finite containing subspace. -/
theorem compressionDet_eq (A : H →L[ℂ] H) (hA : IsFiniteRank A)
    (S T : Submodule ℂ H) [FiniteDimensional ℂ S] [FiniteDimensional ℂ T]
    (hS : LinearMap.range A.toLinearMap ≤ S) (hT : LinearMap.range A.toLinearMap ≤ T)
    (z : ℂ) : compressionDet S A z = compressionDet T A z := by
  rw [← finiteDet_eq_compression A hA S hS, ← finiteDet_eq_compression A hA T hT]

/-- Every finite coefficient-space factorization gives the same determinant. -/
theorem finiteDet_eq_factorization {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : H →L[ℂ] H) (hA : IsFiniteRank A)
    (U : V →ₗ[ℂ] H) (B : H →ₗ[ℂ] V) (hfactor : A.toLinearMap = U.comp B)
    (z : ℂ) :
    finiteDet A hA z = LinearMap.det (LinearMap.id + z • B.comp U) := by
  let S := LinearMap.range U
  have hS : LinearMap.range A.toLinearMap ≤ S := by
    rw [hfactor]
    exact LinearMap.range_comp_le_range B U
  rw [finiteDet_eq_compression A hA S hS]
  let U' : V →ₗ[ℂ] S := U.rangeRestrict
  let B' : S →ₗ[ℂ] V := B.comp S.subtype
  have hUB : U'.comp B' =
      (S.orthogonalProjectionOnto.comp (A.comp S.subtypeL)).toLinearMap := by
    ext x
    have hx : U (B x) = A x := congrArg (fun f : H →ₗ[ℂ] H => f x) hfactor.symm
    change U (B x) = (S.orthogonalProjectionOnto (A x) : H)
    rw [hx]
    exact (S.starProjection_eq_self_iff.mpr (hS ⟨x,rfl⟩)).symm
  have hBU : B'.comp U' = B.comp U := by ext x; rfl
  have hh := (det_one_add_comp U' B' z).symm
  rw [hUB,hBU] at hh
  exact hh

/-- Ambient determinant compatibility requires finite-dimensional ambient space. -/
theorem finiteDet_finiteDimensional [FiniteDimensional ℂ H]
    (A : H →L[ℂ] H) (hA : IsFiniteRank A) (z : ℂ) :
    finiteDet A hA z = LinearMap.det (LinearMap.id + z • A.toLinearMap) := by
  exact finiteDet_eq_factorization A hA A.toLinearMap LinearMap.id (by ext x; rfl) z

/-- The zero operator has determinant one on every ambient Hilbert space. -/
@[simp] theorem finiteDet_zero (z : ℂ) :
    finiteDet (0 : H →L[ℂ] H) finiteRank_zero z = 1 := by
  rw [finiteDet_eq_factorization (V := ℂ) _ _ 0 0 (by ext x; simp)]
  simp

/-- A nuclear truncation has the finite coefficient matrix `φ_i(v_j)`. -/
theorem finiteDet_truncate (p : NuclearSeries H H) (N : ℕ) (z : ℂ) :
    finiteDet (p.truncate N) (p.finiteDimensional_range_truncate N) z =
      Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ) +
        z • Matrix.of (fun i j : Fin N => p.functional i (p.vector j))) := by
  rw [finiteDet_eq_factorization _ _ (p.synthesis N) (p.analysis N) (p.factorization N).symm,
    ← LinearMap.det_toMatrix']
  have hm : LinearMap.toMatrix' ((p.analysis N).comp (p.synthesis N)) =
      Matrix.of (fun i j : Fin N => p.functional i (p.vector j)) := by
    ext i j
    simp [LinearMap.toMatrix', NuclearSeries.synthesis, NuclearSeries.analysis]
  simp only [map_add, map_smul, LinearMap.toMatrix'_id, hm]

/-- The exact rank-one determinant, including zero and nilpotent rank-one maps. -/
theorem finiteDet_rankOne (φ : H →L[ℂ] ℂ) (v : H) (z : ℂ) :
    finiteDet (φ.smulRight v) (finiteRank_smulRight φ v) z = 1 + z * φ v := by
  let U : ℂ →ₗ[ℂ] H := LinearMap.toSpanSingleton ℂ H v
  rw [finiteDet_eq_factorization _ _ U φ.toLinearMap (by ext c; rfl)]
  have he : LinearMap.id + z • φ.toLinearMap.comp U =
      (1 + z * φ v) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    ext c
    simp [U, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [he, LinearMap.det_smul]
  simp

end Foundations.FiniteDeterminant
