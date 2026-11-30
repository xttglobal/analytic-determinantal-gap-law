/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Directional.RealPath

/-! # Dimension-independent finite determinant perturbation estimate

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The real normed mean-value
inequality integrates the pointwise gauge bound on the segment.
Both endpoints are evaluated in a constructed common finite containing
space. No infinite-dimensional ambient determinant or inverse is used.
-/
noncomputable section
namespace Foundations.FiniteDeterminant.Directional
open scoped Topology
open Set HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A common containing subspace contains the difference range. -/
theorem range_sub_le (S : Submodule ℂ H) (A B : H →L[ℂ] H)
    (hA : LinearMap.range A.toLinearMap ≤ S) (hB : LinearMap.range B.toLinearMap ≤ S) :
    LinearMap.range (A - B).toLinearMap ≤ S := by
  rintro y ⟨x, rfl⟩
  exact S.sub_mem (hA ⟨x, rfl⟩) (hB ⟨x, rfl⟩)

/-- It also contains every affine point, for every complex parameter. -/
theorem range_affine_le (S : Submodule ℂ H) (A B : H →L[ℂ] H)
    (hA : LinearMap.range A.toLinearMap ≤ S) (hB : LinearMap.range B.toLinearMap ≤ S) (t : ℂ) :
    LinearMap.range (B + t • (A - B)).toLinearMap ≤ S := by
  rintro y ⟨x, rfl⟩
  exact S.add_mem (hB ⟨x, rfl⟩)
    (S.smul_mem t (S.sub_mem (hA ⟨x, rfl⟩) (hB ⟨x, rfl⟩)))

/-- Sharp segment estimate in any fixed finite orthogonal compression. -/
theorem compressionDet_perturbation_bound_sharp (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A B : H →L[ℂ] H) (hA : IsNuclear A) (hB : IsNuclear B) (z : ℂ) :
    ‖compressionDet S A z - compressionDet S B z‖ ≤
      ‖z‖ * nuclearGauge (A - B) * Real.exp (‖z‖ * (nuclearGauge A + nuclearGauge B)) := by
  let f : ℝ → ℂ := fun t => compressionDet S (B + (t : ℂ) • (A - B)) z
  let f' : ℝ → ℂ := fun t => compressedDirection S z (B + (t : ℂ) • (A - B)) (A - B)
  have hd (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (f' t) (Icc (0 : ℝ) 1) t :=
    (compressionDet_real_hasDerivAt S z B (A - B) t).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖f' t‖ ≤ ‖z‖ * nuclearGauge (A - B) *
        Real.exp (‖z‖ * (nuclearGauge A + nuclearGauge B)) := by
    apply (norm_directional_le_gauges S _ _ (hB.add ((hA.sub hB).smul (t : ℂ)))
      (hA.sub hB) z).trans
    apply mul_le_mul_of_nonneg_left _
      (mul_nonneg (norm_nonneg z) (nuclearGauge_nonneg (hA.sub hB)))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (nuclearGauge_affine_le A B hA hB t ⟨ht.1, ht.2.le⟩) (norm_nonneg z))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa [f] using h

/-- The common containing space is constructed from the two finite ranges. -/
theorem finiteDet_perturbation_bound_sharp (A B : H →L[ℂ] H)
    (hA : IsFiniteRank A) (hB : IsFiniteRank B) (z : ℂ) :
    ‖finiteDet A hA z - finiteDet B hB z‖ ≤
      ‖z‖ * nuclearGauge (A - B) * Real.exp (‖z‖ * (nuclearGauge A + nuclearGauge B)) := by
  letI := hA
  letI := hB
  let S := LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap
  have hAS : LinearMap.range A.toLinearMap ≤ S := le_sup_left
  have hBS : LinearMap.range B.toLinearMap ≤ S := le_sup_right
  rw [finiteDet_eq_compression A hA S hAS, finiteDet_eq_compression B hB S hBS]
  exact compressionDet_perturbation_bound_sharp S A B
    (isNuclear_of_finiteRank A hA) (isNuclear_of_finiteRank B hB) z

/-- The weaker estimate, with an extra `1` in the exponent, follows from the sharp one. -/
theorem finiteDet_perturbation_bound (A B : H →L[ℂ] H)
    (hA : IsFiniteRank A) (hB : IsFiniteRank B) (z : ℂ) :
    ‖finiteDet A hA z - finiteDet B hB z‖ ≤
      ‖z‖ * nuclearGauge (A - B) * Real.exp (1 + ‖z‖ * (nuclearGauge A + nuclearGauge B)) := by
  apply (finiteDet_perturbation_bound_sharp A B hA hB z).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg z)
    (nuclearGauge_nonneg ((isNuclear_of_finiteRank A hA).sub (isNuclear_of_finiteRank B hB))))
  apply Real.exp_le_exp.mpr
  linarith

/-- The sharp bound in the nuclear-map norms. -/
theorem finiteDet_perturbation_bound_nuclearNorm (A B : NuclearMap H H)
    (hA : IsFiniteRank A.toContinuousLinearMap) (hB : IsFiniteRank B.toContinuousLinearMap) (z : ℂ) :
    ‖finiteDet A.toContinuousLinearMap hA z - finiteDet B.toContinuousLinearMap hB z‖ ≤
      ‖z‖ * ‖A - B‖ * Real.exp (‖z‖ * (‖A‖ + ‖B‖)) :=
  finiteDet_perturbation_bound_sharp _ _ hA hB z

end Foundations.FiniteDeterminant.Directional
