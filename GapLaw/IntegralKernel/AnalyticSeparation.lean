/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
open scoped BigOperators ENNReal
namespace GapLaw.IntegralKernel.AnalyticSeparation

def axis {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℝ × ℝ :=
  if i∈s then (1,0) else (0,1)

def coefficient {n : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℂ)
    (s : Finset (Fin n)) : ℂ := P (axis s)

lemma axis_norm {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ‖axis s i‖=1 := by
  by_cases hi : i∈s <;> simp [axis,hi,Prod.norm_def]

lemma coefficient_norm {n : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℂ)
    (s : Finset (Fin n)) : ‖coefficient P s‖≤‖P‖ := by
  have h := P.le_opNorm (axis s)
  simp_rw [axis_norm] at h
  simpa only [coefficient,Finset.prod_const_one,mul_one] using h

lemma coordinate_product {n : ℕ} (s : Finset (Fin n)) (x y : ℝ) :
    (∏ i : Fin n, if i∈s then x else y)=x^s.card*y^(n-s.card) := by
  rw [Finset.prod_ite]
  have h1 : Finset.univ.filter (fun i : Fin n => i∈s)=s := by ext i; simp
  have h2 : Finset.univ.filter (fun i : Fin n => ¬i∈s)=sᶜ := by ext i; simp
  rw [h1,h2]
  simp only [Finset.prod_const,Finset.card_compl,Fintype.card_fin]

/-- Finite separation of each multilinear analytic coefficient,
including the zeroth degree. -/
theorem expansion {n : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℂ) (x y : ℝ) :
    P (fun _ => (x,y))=
      ∑ s : Finset (Fin n), (x^s.card*y^(n-s.card)) • coefficient P s := by
  have hxy : (fun _ : Fin n => (x,y))=
      (fun _ => x • ((1,0):ℝ × ℝ))+(fun _ => y • ((0,1):ℝ × ℝ)) := by
    funext i
    ext <;> simp
  rw [hxy,P.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have hs : s.piecewise (fun _ => x • ((1,0):ℝ × ℝ))
      (fun _ => y • ((0,1):ℝ × ℝ))=
      (fun i => (if i∈s then x else y) • axis s i) := by
    funext i
    by_cases hi : i∈s <;> simp [Finset.piecewise,axis,hi]
  rw [hs,P.map_smul_univ,coordinate_product]
  rfl

/-- The finite separation costs only the factor 2 in the convergence radius. -/
theorem degree_mass {n : ℕ}
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℂ)
    (r : ℝ) (hr : 0≤r) :
    (∑ s : Finset (Fin n), ‖coefficient P s‖*r^n)≤‖P‖*(2*r)^n := by
  calc
    _ ≤ ∑ _s : Finset (Fin n), ‖P‖*r^n := by
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_right (coefficient_norm P s) (pow_nonneg hr _)
    _ = (2:ℝ)^n*(‖P‖*r^n) := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ = ‖P‖*(2*r)^n := by rw [mul_pow]; ring

/-- Positive analytic convergence radius yields a summable separated
coefficient mass on a smaller square. -/
theorem separated_summable (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (r : NNReal) (hr : ((2*r : NNReal) : ENNReal)<p.radius) :
    Summable (fun n => ∑ s : Finset (Fin n), ‖coefficient (p n) s‖*(r:ℝ)^n) := by
  have hs : Summable (fun n => ‖p n‖*(2*(r:ℝ))^n) := by
    simpa using p.summable_norm_mul_pow hr
  apply Summable.of_nonneg_of_le _ (fun n => degree_mass (p n) r r.coe_nonneg) hs
  intro n
  exact Finset.sum_nonneg (fun s _ => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))
end GapLaw.IntegralKernel.AnalyticSeparation
