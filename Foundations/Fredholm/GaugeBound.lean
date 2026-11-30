/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.FiniteExpansion
import Mathlib.Topology.Order.Monotone

/-! # Nuclear gauge bounds for finite-range determinants

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Finite orthogonal compression permits passage from every
nuclear presentation to its mass bound and then to the nuclear gauge.
-/
noncomputable section
namespace Foundations.FiniteDeterminant
open scoped BigOperators Topology
open Filter HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Determinants of a fixed finite-dimensional ambient operator are continuous. -/
theorem continuous_ambientDet [FiniteDimensional ℂ H] (z : ℂ) :
    Continuous (fun A : H →L[ℂ] H => LinearMap.det (LinearMap.id + z • A.toLinearMap)) := by
  change Continuous (fun A : H →L[ℂ] H => (ContinuousLinearMap.id ℂ H + z • A).det)
  apply ContinuousLinearMap.continuous_det.comp
  fun_prop

/-- In fixed finite dimension, every nuclear presentation bounds the determinant. -/
theorem norm_ambientDet_le_exp_mass [FiniteDimensional ℂ H]
    (p : NuclearSeries H H) (z : ℂ) :
    ‖LinearMap.det (LinearMap.id + z • p.operator.toLinearMap)‖ ≤ Real.exp (‖z‖ * p.mass) := by
  have hlim := ((continuous_ambientDet (H := H) z).norm.tendsto p.operator).comp p.truncate_tendsto
  apply le_of_tendsto hlim
  filter_upwards [] with N
  simp only [Function.comp_apply]
  rw [← finiteDet_finiteDimensional _ (p.finiteDimensional_range_truncate N)]
  apply (norm_finiteDet_truncate_le_exp p N z).trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
  have hh := p.summable_mass.sum_le_tsum (Finset.range N)
    (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  simpa only [NuclearSeries.mass, ← Fin.sum_univ_eq_sum_range] using hh

/-- Restriction of functionals and orthogonal projection of vectors cannot increase mass. -/
theorem compressed_mass_le (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (p : NuclearSeries H H) :
    ((p.precompose S.subtypeL).postcompose S.orthogonalProjectionOnto).mass ≤ p.mass := by
  have hP : ‖S.orthogonalProjectionOnto‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by simpa using S.norm_orthogonalProjectionOnto_apply_le x)
  calc
    _ ≤ ‖S.orthogonalProjectionOnto‖ * (p.precompose S.subtypeL).mass :=
      (p.precompose S.subtypeL).postcompose_mass_le _
    _ ≤ (p.precompose S.subtypeL).mass :=
      mul_le_of_le_one_left (p.precompose S.subtypeL).mass_nonneg hP
    _ ≤ p.mass * ‖S.subtypeL‖ := p.precompose_mass_le _
    _ ≤ p.mass := mul_le_of_le_one_right p.mass_nonneg S.norm_subtypeL_le

/-- Any presentation of a finite-range operator gives the same exponential bound. -/
theorem norm_finiteDet_le_exp_mass (A : H →L[ℂ] H) (hA : IsFiniteRank A)
    (p : NuclearSeries H H) (hp : p.operator = A) (z : ℂ) :
    ‖finiteDet A hA z‖ ≤ Real.exp (‖z‖ * p.mass) := by
  letI := hA
  let S := LinearMap.range A.toLinearMap
  rw [finiteDet_eq_compression A hA S le_rfl]
  have hh := norm_ambientDet_le_exp_mass
    ((p.precompose S.subtypeL).postcompose S.orthogonalProjectionOnto) z
  rw [NuclearSeries.postcompose_operator, NuclearSeries.precompose_operator, hp] at hh
  exact hh.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (compressed_mass_le S p) (norm_nonneg z)))

/-- The finite-range bound uses the infimum over all nuclear presentations. -/
theorem norm_finiteDet_le_exp_gauge (A : H →L[ℂ] H) (hA : IsFiniteRank A) (z : ℂ) :
    ‖finiteDet A hA z‖ ≤ Real.exp (‖z‖ * nuclearGauge A) := by
  have hc : IsClosed {a : ℝ | ‖finiteDet A hA z‖ ≤ Real.exp (‖z‖ * a)} :=
    isClosed_le continuous_const (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hs : {a : ℝ | ∃ p : NuclearSeries H H, p.operator = A ∧ p.mass = a} ⊆
      {a : ℝ | ‖finiteDet A hA z‖ ≤ Real.exp (‖z‖ * a)} := by
    rintro a ⟨p, hp, rfl⟩
    exact norm_finiteDet_le_exp_mass A hA p hp z
  exact closure_minimal hs hc (csInf_mem_closure
    (presentationMasses_nonempty (isNuclear_of_finiteRank A hA)) (presentationMasses_bddBelow A))

end Foundations.FiniteDeterminant
