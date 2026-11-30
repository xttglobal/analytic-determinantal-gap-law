/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.EndpointParameter
import Mathlib.Analysis.Analytic.ConvergenceRadius
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace GapLaw.IntegralKernel.EndpointLift
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]

/-- Finite fixed-feature lift of the axis coefficients. Every parameter
coefficient is a multilinear map. -/
def lift (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (B : (n : ℕ) → Finset (Fin n) → Finset (Fin n) → G) :
    FormalMultilinearSeries ℝ (ℝ × ℝ) G := fun n =>
  ∑ S : Finset (Fin n), ∑ U : Finset (Fin n),
    EndpointParameter.monomial U (AnalyticSeparation.coefficient (p n) S • B n S U)

lemma norm_lift_le (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (B : (n : ℕ) → Finset (Fin n) → Finset (Fin n) → G)
    (C : ℝ) (hC : 0≤C) (hB : ∀ n S U, ‖B n S U‖≤C) (n : ℕ) :
    ‖lift p B n‖≤C*4^n*‖p n‖ := by
  calc
    _ ≤ ∑ S : Finset (Fin n), ∑ U : Finset (Fin n),
        ‖EndpointParameter.monomial U (AnalyticSeparation.coefficient (p n) S • B n S U)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun S _ => norm_sum_le _ _))
    _ ≤ ∑ _S : Finset (Fin n), ∑ _U : Finset (Fin n), ‖p n‖*C := by
      apply Finset.sum_le_sum
      intro S _
      apply Finset.sum_le_sum
      intro U _
      apply (EndpointParameter.norm_monomial_le _ _).trans
      rw [norm_smul]
      exact mul_le_mul (AnalyticSeparation.coefficient_norm (p n) S) (hB n S U)
        (norm_nonneg _) (norm_nonneg _)
    _ = C*4^n*‖p n‖ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [← mul_assoc,← mul_pow]
      norm_num <;> ring

/-- The original analytic radius supplies summability of the lifted nuclear
coefficients. -/
theorem summable_norm_mul_pow (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (B : (n : ℕ) → Finset (Fin n) → Finset (Fin n) → G)
    (C : ℝ) (hC : 0≤C) (hB : ∀ n S U, ‖B n S U‖≤C)
    (r : NNReal) (hr : ((4*r : NNReal) : ENNReal)<p.radius) :
    Summable (fun n => ‖lift p B n‖*(r:ℝ)^n) := by
  have hp : Summable (fun n => ‖p n‖*(4*(r:ℝ))^n) := by
    simpa using p.summable_norm_mul_pow hr
  have hs := hp.mul_left C
  apply Summable.of_nonneg_of_le _ _ hs
  · intro n
    exact mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
  · intro n
    calc
      _ ≤ (C*4^n*‖p n‖)*(r:ℝ)^n :=
        mul_le_mul_of_nonneg_right (norm_lift_le p B C hC hB n) (pow_nonneg r.coe_nonneg _)
      _ = _ := by rw [mul_pow]; ring

/-- A quantitative radius lower bound for the fixed-feature lift. -/
theorem le_radius (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (B : (n : ℕ) → Finset (Fin n) → Finset (Fin n) → G)
    (C : ℝ) (hC : 0≤C) (hB : ∀ n S U, ‖B n S U‖≤C)
    (r : NNReal) (hr : ((4*r : NNReal) : ENNReal)<p.radius) :
    (r : ENNReal)≤(lift p B).radius :=
  (lift p B).le_radius_of_summable (summable_norm_mul_pow p B C hC hB r hr)

end GapLaw.IntegralKernel.EndpointLift
