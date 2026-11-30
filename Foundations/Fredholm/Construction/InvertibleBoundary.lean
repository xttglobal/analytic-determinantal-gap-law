/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Invertible
import Foundations.Fredholm.Construction.Boundary

/-! # Zero and singular cases of Fredholm invertibility

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3.
-/
noncomputable section
namespace Foundations.Fredholm
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Parameter zero has determinant one and an invertible identity operator. -/
theorem invertibility_at_zero (A : NuclearMap H H) :
    fredholmDet A 0 = 1 ∧ IsUnit (1 + (0 : ℂ) • A.toContinuousLinearMap) := by simp

/-- On the zero Hilbert space the criterion includes every operator and scalar. -/
theorem invertibility_zero_space [Subsingleton H] (A : NuclearMap H H) (z : ℂ) :
    fredholmDet A z = 1 ∧ IsUnit (1 + z • A.toContinuousLinearMap) := by
  refine ⟨fredholmDet_zero_hilbert A z, (fredholmDet_ne_zero_iff_isUnit A z).mp ?_⟩
  rw [fredholmDet_zero_hilbert]
  exact one_ne_zero

/-- The concrete singular scalar example is not a unit as a bounded operator. -/
theorem singular_scalar_not_isUnit :
    ¬ IsUnit (1 + (nuclearRankOne (ContinuousLinearMap.id ℂ ℂ) (-1 : ℂ)).toContinuousLinearMap) := by
  have h := fredholmDet_ne_zero_iff_isUnit
    (nuclearRankOne (ContinuousLinearMap.id ℂ ℂ) (-1 : ℂ)) 1
  simpa [fredholmDet_singular_scalar] using h.symm

end Foundations.Fredholm
