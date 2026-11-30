/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Multiply
import Foundations.Fredholm.Construction.Compact
import Foundations.Fredholm.Construction.EigenZero

/-! # Fredholm invertibility criterion

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. A bounded inverse
provides a nuclear inverse correction. In the other direction compactness
and the Fredholm alternative provide an eigenvector, whose corrected
finite approximants have zero determinants.
-/
noncomputable section
namespace Foundations.Fredholm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded inverse gives a nuclear correction and a nonzero determinant. -/
theorem fredholmDet_ne_zero_of_isUnit (A : NuclearMap H H)
    (h : IsUnit (1 + A.toContinuousLinearMap)) : fredholmDet A 1 ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  let C := NuclearMap.precompose (↑u⁻¹ : H →L[ℂ] H) (-A)
  have he : C + A + product C A = 0 := by
    apply NuclearMap.ext
    change (-A.toContinuousLinearMap) * (↑u⁻¹ : H →L[ℂ] H) + A.toContinuousLinearMap +
      ((-A.toContinuousLinearMap) * (↑u⁻¹ : H →L[ℂ] H)) * A.toContinuousLinearMap = 0
    calc
      _ = -A.toContinuousLinearMap * ((↑u⁻¹ : H →L[ℂ] H) * (1 + A.toContinuousLinearMap)) +
          A.toContinuousLinearMap := by noncomm_ring
      _ = 0 := by rw [← hu, u.inv_mul]; simp
  have hd := fredholmDet_multiplicative C A
  rw [he, fredholmDet_zero] at hd
  intro hz
  rw [hz, mul_zero] at hd
  exact one_ne_zero hd

/-- The determinant detects bounded invertibility of the operator. -/
theorem fredholmDet_ne_zero_iff_isUnit (A : NuclearMap H H) (z : ℂ) :
    fredholmDet A z ≠ 0 ↔ IsUnit (1 + z • A.toContinuousLinearMap) := by
  have hs : fredholmDet (z • A) 1 = fredholmDet A z := by rw [fredholmDet_smul]; simp
  rw [← hs]
  change fredholmDet (z • A) 1 ≠ 0 ↔ IsUnit (1 + (z • A).toContinuousLinearMap)
  constructor
  · intro hd
    rcases (nuclear_isCompactOperator (z • A)).hasEigenvalue_or_mem_resolventSet
        (μ := (-1 : ℂ)) (by norm_num) with he | hr
    · obtain ⟨e, he⟩ := he.exists_hasEigenvector
      have heq : (z • A).toContinuousLinearMap e = -e := by simpa using he.apply_eq_smul
      exact (hd (fredholmDet_eq_zero_of_eigenvector (z • A) e he.2 heq)).elim
    · rw [spectrum.mem_resolventSet_iff] at hr
      have hh : algebraMap ℂ (H →L[ℂ] H) (-1) - (z • A).toContinuousLinearMap =
          -(1 + (z • A).toContinuousLinearMap) := by simp [sub_eq_add_neg, add_comm]
      rw [hh, IsUnit.neg_iff] at hr
      exact hr
  · exact fredholmDet_ne_zero_of_isUnit (z • A)

end Foundations.Fredholm
