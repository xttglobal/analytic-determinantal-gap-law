/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Limit

/-! # Bounded-factor cross-space cyclic determinant identity

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Finite-rank
factorization through the range gives both determinants the same
finite coordinate operator. The two continuous ideal maps give the limit.
-/
noncomputable section
open scoped Topology
open Filter
namespace Foundations.Fredholm
open HilbertTrace FiniteDeterminant
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A factorization through a finite-dimensional space proves finite rank. -/
theorem finiteRank_of_factorization {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : E →L[ℂ] E) (U : V →ₗ[ℂ] E) (Q : E →ₗ[ℂ] V)
    (h : A.toLinearMap = U.comp Q) : IsFiniteRank A := by
  change FiniteDimensional ℂ (LinearMap.range A.toLinearMap)
  rw [h]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range Q U)

/-- A bounded left composite of a finite-rank map is finite rank. -/
theorem finiteRank_postcompose (T : NuclearMap E F) (B : F →L[ℂ] E)
    (hT : IsFiniteRank T.toContinuousLinearMap) :
    IsFiniteRank (NuclearMap.postcompose B T).toContinuousLinearMap := by
  letI := hT
  exact finiteRank_of_factorization _
    (B.toLinearMap.comp (LinearMap.range T.toContinuousLinearMap.toLinearMap).subtype)
    T.toContinuousLinearMap.toLinearMap.rangeRestrict (by ext x; rfl)

/-- A bounded right composite of a finite-rank map is finite rank. -/
theorem finiteRank_precompose (T : NuclearMap E F) (B : F →L[ℂ] E)
    (hT : IsFiniteRank T.toContinuousLinearMap) :
    IsFiniteRank (NuclearMap.precompose B T).toContinuousLinearMap := by
  letI := hT
  exact finiteRank_of_factorization _
    (LinearMap.range T.toContinuousLinearMap.toLinearMap).subtype
    (T.toContinuousLinearMap.toLinearMap.rangeRestrict.comp B.toLinearMap) (by ext x; rfl)

/-- Both finite determinants equal the determinant of one coordinate operator. -/
theorem finiteValue_cyclic (T : NuclearMap E F) (B : F →L[ℂ] E)
    (hT : IsFiniteRank T.toContinuousLinearMap) (z : ℂ) :
    finiteValue (NuclearMap.postcompose B T) (finiteRank_postcompose T B hT) z =
      finiteValue (NuclearMap.precompose B T) (finiteRank_precompose T B hT) z := by
  letI := hT
  let U := (LinearMap.range T.toContinuousLinearMap.toLinearMap).subtype
  let Q := T.toContinuousLinearMap.toLinearMap.rangeRestrict
  unfold finiteValue
  rw [finiteDet_eq_factorization _ _ (B.toLinearMap.comp U) Q (by ext x; rfl),
    finiteDet_eq_factorization _ _ U (Q.comp B.toLinearMap) (by ext x; rfl)]
  rfl

/-- The bounded-factor cyclic identity permits distinct and infinite-dimensional spaces. -/
theorem fredholmDet_cyclic (T : NuclearMap E F) (B : F →L[ℂ] E) (z : ℂ) :
    fredholmDet (NuclearMap.postcompose B T) z = fredholmDet (NuclearMap.precompose B T) z := by
  obtain ⟨u, hfin, hu⟩ := T.exists_finiteRank_approximation
  have hl := finiteRank_tendsto_fredholmDet (fun n => NuclearMap.postcompose B (u n))
    (fun n => finiteRank_postcompose (u n) B (hfin n)) _
    ((NuclearMap.postcompose B).continuous.tendsto T |>.comp hu) z
  have hr := finiteRank_tendsto_fredholmDet (fun n => NuclearMap.precompose B (u n))
    (fun n => finiteRank_precompose (u n) B (hfin n)) _
    ((NuclearMap.precompose B).continuous.tendsto T |>.comp hu) z
  apply tendsto_nhds_unique hl
  exact hr.congr' (Eventually.of_forall fun n => (finiteValue_cyclic (u n) B (hfin n) z).symm)

end Foundations.Fredholm
