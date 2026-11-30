/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Limit
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! # Compactness of nuclear operators

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. Finite-range
factorization gives compactness of each approximant. Nuclear convergence
implies operator-norm convergence, and the compact operators are closed.
-/
noncomputable section
open scoped Topology
open Filter
namespace Foundations.Fredholm
open HilbertTrace
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Every finite-range bounded operator is compact. -/
theorem compact_of_finiteRank (A : E →L[ℂ] F) (hA : IsFiniteRank A) : IsCompactOperator A := by
  letI := hA
  let S := LinearMap.range A.toLinearMap
  let Q : E →L[ℂ] S := A.codRestrict S (fun x => ⟨x,rfl⟩)
  have hQ : IsCompactOperator Q := isCompactOperator_of_locallyCompactSpace_dom Q
  exact hQ.clm_comp S.subtypeL

/-- Every nuclear operator is compact. -/
theorem nuclear_isCompactOperator (A : NuclearMap E F) : IsCompactOperator A.toContinuousLinearMap := by
  obtain ⟨u, hfin, hu⟩ := A.exists_finiteRank_approximation
  have hop := (NuclearMap.toOperator.continuous.tendsto A).comp hu
  exact isCompactOperator_of_tendsto hop (Eventually.of_forall fun n => compact_of_finiteRank _ (hfin n))

end Foundations.Fredholm
