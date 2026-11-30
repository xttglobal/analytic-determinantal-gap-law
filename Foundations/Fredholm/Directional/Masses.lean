/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Directional.Compression

/-! # Simultaneous presentation limits for directional determinants

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Both finite prefixes converge
in the same fixed finite space. Joint continuity of the derivative
passes the sharp finite bound to every pair of nuclear presentations.
-/
noncomputable section
namespace Foundations.FiniteDeterminant.Directional
open scoped BigOperators Topology
open Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A nuclear prefix is its finite rank-one presentation. -/
theorem truncate_eq_finiteSum (p : NuclearSeries H H) (N : ℕ) :
    p.truncate N = ∑ i : Fin N, (p.functional i).smulRight (p.vector i) := by
  exact (Fin.sum_univ_eq_sum_range
    (fun n => (p.functional n).smulRight (p.vector n)) N).symm

/-- Every finite prefix mass is bounded by its summable presentation mass. -/
theorem prefix_mass_le (p : NuclearSeries H H) (N : ℕ) :
    (∑ i : Fin N, ‖p.functional i‖ * ‖p.vector i‖) ≤ p.mass := by
  have h := p.summable_mass.sum_le_tsum (Finset.range N)
    (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  simpa only [NuclearSeries.mass, ← Fin.sum_univ_eq_sum_range] using h

section Finite
variable [FiniteDimensional ℂ H]

/-- Simultaneous convergence of the base and direction through the derivative. -/
theorem ambientDirection_truncate_tendsto (p q : NuclearSeries H H) (z : ℂ) :
    Tendsto (fun N => ambientDirection z (p.truncate N) (q.truncate N)) atTop
      (𝓝 (ambientDirection z p.operator q.operator)) := by
  exact (compressionDet_direction_continuous z).continuousAt.tendsto.comp
    (p.truncate_tendsto.prodMk_nhds q.truncate_tendsto)

/-- The fixed-space derivative is bounded by every pair of presentation masses. -/
theorem norm_ambientDirection_le_masses (p q : NuclearSeries H H) (z : ℂ) :
    ‖ambientDirection z p.operator q.operator‖ ≤ ‖z‖ * q.mass * Real.exp (‖z‖ * p.mass) := by
  apply le_of_tendsto (ambientDirection_truncate_tendsto p q z).norm
  filter_upwards [] with N
  rw [truncate_eq_finiteSum, truncate_eq_finiteSum]
  apply (norm_ambientDirection_finiteSum_le _ _ _ _ z).trans
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (prefix_mass_le q N) (norm_nonneg z)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (prefix_mass_le p N) (norm_nonneg z))
  · exact (Real.exp_pos _).le
  · exact mul_nonneg (norm_nonneg z) q.mass_nonneg

end Finite

/-- Every presenting pair bounds the derivative after the same finite compression. -/
theorem norm_compressedDirection_le_masses (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A D : H →L[ℂ] H) (p q : NuclearSeries H H)
    (hp : p.operator = A) (hq : q.operator = D) (z : ℂ) :
    ‖compressedDirection S z A D‖ ≤ ‖z‖ * q.mass * Real.exp (‖z‖ * p.mass) := by
  let pS := (p.precompose S.subtypeL).postcompose S.orthogonalProjectionOnto
  let qS := (q.precompose S.subtypeL).postcompose S.orthogonalProjectionOnto
  have h := norm_ambientDirection_le_masses pS qS z
  simp only [pS, qS, NuclearSeries.postcompose_operator, NuclearSeries.precompose_operator, hp, hq] at h
  apply h.trans
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (compressed_mass_le S q) (norm_nonneg z)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (compressed_mass_le S p) (norm_nonneg z))
  · exact (Real.exp_pos _).le
  · exact mul_nonneg (norm_nonneg z) q.mass_nonneg

end Foundations.FiniteDeterminant.Directional
