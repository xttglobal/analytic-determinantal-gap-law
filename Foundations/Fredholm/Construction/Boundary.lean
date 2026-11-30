/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Geometric
import Foundations.Fredholm.Construction.Continuity

/-! # Special cases of the Fredholm determinant

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Finite compatibility
retains zero, rank-one, nilpotent and singular cases. The geometric diagonal
provides a separate infinite-rank example.
-/
noncomputable section
namespace Foundations.Fredholm
open FiniteDeterminant HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The infinite construction recovers the exact rank-one formula. -/
theorem fredholmDet_rankOne (φ : H →L[ℂ] ℂ) (v : H) (z : ℂ) :
    fredholmDet (nuclearRankOne φ v) z = 1 + z * φ v := by
  rw [fredholmDet_finiteRank _ (finiteRank_smulRight φ v)]
  exact finiteDet_rankOne φ v z

/-- A nilpotent rank-one operator has determinant one at every scalar. -/
theorem fredholmDet_nilpotent_rankOne (φ : H →L[ℂ] ℂ) (v : H) (hv : φ v = 0) (z : ℂ) :
    fredholmDet (nuclearRankOne φ v) z = 1 := by
  rw [fredholmDet_rankOne]
  simp [hv]

/-- The zero Hilbert space has determinant one for its operators. -/
theorem fredholmDet_zero_hilbert [Subsingleton H] (A : NuclearMap H H) (z : ℂ) :
    fredholmDet A z = 1 := by
  have hA : A = 0 := NuclearMap.ext (Subsingleton.elim _ _)
  rw [hA, fredholmDet_zero]

/-- Coincident perturbation endpoints give exact zero. -/
theorem fredholmDet_same_endpoint (A : NuclearMap H H) (z : ℂ) :
    ‖fredholmDet A z - fredholmDet A z‖ = 0 ∧
      ‖z‖ * ‖A - A‖ * Real.exp (‖z‖ * (‖A‖ + ‖A‖)) = 0 := by simp

/-- A concrete singular scalar base has determinant zero under the limit construction. -/
theorem fredholmDet_singular_scalar :
    fredholmDet (nuclearRankOne (ContinuousLinearMap.id ℂ ℂ) (-1 : ℂ)) 1 = 0 := by
  rw [fredholmDet_rankOne]
  simp

/-- A concrete nilpotent rank-one operator has nuclear norm one and determinant one. -/
theorem fredholmDet_concrete_nilpotent (z : ℂ) :
    let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let φ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := innerSL ℂ (EuclideanSpace.single 1 1)
    ‖nuclearRankOne φ v‖ = 1 ∧ fredholmDet (nuclearRankOne φ v) z = 1 := by
  change ‖nuclearRankOne (innerSL ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))
      (EuclideanSpace.single 0 1)‖ = 1 ∧ _
  constructor
  · rw [norm_nuclearRankOne, innerSL_apply_norm]
    simp [PiLp.norm_single]
  apply fredholmDet_nilpotent_rankOne
  change inner ℂ (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (EuclideanSpace.single 0 1) = 0
  simp [EuclideanSpace.inner_single_left]

end Foundations.Fredholm
