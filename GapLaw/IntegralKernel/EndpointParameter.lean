/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.AnalyticSeparation
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace GapLaw.IntegralKernel.EndpointParameter
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n : ℕ}

/-- Coordinate projections for affine endpoint parameters. -/
def projection (U : Finset (Fin n)) (i : Fin n) : (ℝ × ℝ) →L[ℝ] ℝ :=
  if i∈U then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ

lemma norm_projection_le (U : Finset (Fin n)) (i : Fin n) : ‖projection U i‖≤1 := by
  by_cases hi : i∈U
  · simpa [projection,hi] using ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  · simpa [projection,hi] using ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ

/-- A parameter monomial is a continuous multilinear coefficient,
including degree zero, with a fixed Banach-valued feature. -/
def monomial (U : Finset (Fin n)) (B : G) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) G :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) B).compContinuousLinearMap (projection U)

lemma norm_monomial_le (U : Finset (Fin n)) (B : G) : ‖monomial U B‖≤‖B‖ := by
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [ContinuousMultilinearMap.norm_mkPiRing]
  apply mul_le_of_le_one_right (norm_nonneg B)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => norm_projection_le U i)

lemma monomial_diagonal (U : Finset (Fin n)) (B : G) (h t : ℝ) :
    monomial U B (fun _ => (h,t))=(t^U.card*h^(n-U.card)) • B := by
  have he : (fun i : Fin n => projection U i (h,t))=
      (fun i : Fin n => if i∈U then t else h) := by
    funext i
    by_cases hi : i∈U <;> simp [projection,hi]
  simp only [monomial,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply]
  rw [he,AnalyticSeparation.coordinate_product]

end GapLaw.IntegralKernel.EndpointParameter
