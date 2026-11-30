/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Nuclear.Gauge
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finite

/-! An infinite-rank Hilbert nuclear operator with geometric eigenvalues.
The summable diagonal construction is a concrete instance of the series route
in Simon, *Trace Ideals and Their Applications*, second edition, Chapters 2–3. -/

namespace Foundations
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def diagonalSeries (e : ℕ → H) (he : Orthonormal ℂ e) : NuclearSeries H H where
  functional n := innerSL ℂ (e n)
  vector n := ((2 : ℂ)⁻¹)^n • e n
  summable_mass := by
    simp only [innerSL_apply_norm, he.norm_eq_one, norm_smul, norm_pow, norm_inv,
      one_mul, mul_one]
    apply summable_geometric_of_lt_one (by positivity)
    norm_num

theorem diagonalSeries_operator_apply (e : ℕ → H) (he : Orthonormal ℂ e) (n : ℕ) :
    (diagonalSeries e he).operator (e n) = ((2 : ℂ)⁻¹)^n • e n := by
  rw [NuclearSeries.operator_apply]
  simp only [diagonalSeries, innerSL_apply_apply, (orthonormal_iff_ite.mp he)]
  simp

theorem diagonalSeries_basis_mem_range (e : ℕ → H) (he : Orthonormal ℂ e) (n : ℕ) :
    e n ∈ LinearMap.range (diagonalSeries e he).operator.toLinearMap := by
  refine ⟨(((2 : ℂ)⁻¹)^n)⁻¹ • e n, ?_⟩
  simp only [ContinuousLinearMap.coe_coe, map_smul, diagonalSeries_operator_apply, smul_smul]
  simp

theorem diagonalSeries_infinite_rank (e : ℕ → H) (he : Orthonormal ℂ e) :
    ¬ FiniteDimensional ℂ (LinearMap.range (diagonalSeries e he).operator.toLinearMap) := by
  intro h
  letI := h
  let v : ℕ → LinearMap.range (diagonalSeries e he).operator.toLinearMap :=
    fun n => ⟨e n, diagonalSeries_basis_mem_range e he n⟩
  have hv : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (LinearMap.range (diagonalSeries e he).operator.toLinearMap).subtype
      he.linearIndependent
  exact Module.Finite.not_linearIndependent_of_infinite v hv

/-- The geometric Hilbert diagonal is nuclear and its range is infinite-dimensional. -/
theorem diagonalSeries_nuclear_infinite_rank (e : ℕ → H) (he : Orthonormal ℂ e) :
    IsNuclear (diagonalSeries e he).operator ∧
      ¬ FiniteDimensional ℂ (LinearMap.range (diagonalSeries e he).operator.toLinearMap) :=
  ⟨(diagonalSeries e he).isNuclear_operator, diagonalSeries_infinite_rank e he⟩

end
end Foundations
