/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace GapLaw

/-- The telescoping polynomial for a difference of two products. -/
def productVariation {R : Type*} [CommRing R] :
    (n : ℕ) → (Fin n → R) → (Fin n → R) → (Fin n → R) → R
  | 0, _, _, _ => 0
  | n+1, p, q, v => v 0 * (∏ i : Fin n, p i.succ) +
      q 0 * productVariation n (fun i => p i.succ) (fun i => q i.succ) (fun i => v i.succ)

theorem product_variation {R : Type*} [CommRing R] (n : ℕ) (p q v : Fin n → R) (t : R)
    (h : ∀ i, p i - q i = t*v i) :
    (∏ i, p i) - (∏ i, q i) = t * productVariation n p q v := by
  induction n with
  | zero => simp [productVariation]
  | succ n ih =>
    rw [Fin.prod_univ_succ p,Fin.prod_univ_succ q,productVariation]
    have ht := ih (fun i => p i.succ) (fun i => q i.succ) (fun i => v i.succ) (fun i => h i.succ)
    linear_combination (∏ i : Fin n, p i.succ) * (h 0) + q 0 * ht

theorem map_productVariation {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (p q v : Fin n → R) :
    f (productVariation n p q v) = productVariation n (fun i => f (p i)) (fun i => f (q i)) (fun i => f (v i)) := by
  induction n with
  | zero => simp [productVariation]
  | succ n ih => simp only [productVariation,map_add,map_mul,map_prod,ih]

theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

/-- The two independent phase orders enter through their product. The two
sinc factors have value one at zero. -/
theorem cosine_difference (t x y : ℝ) (r s : ℕ) :
    Real.cos ((t^r*x+t^s*y)/2) - Real.cos ((t^r*x-t^s*y)/2) =
      t^(r+s)*(-(1/2:ℝ)*x*y*Real.sinc (t^r*x/2)*Real.sinc (t^s*y/2)) := by
  rw [Real.cos_sub_cos]
  have hp : ((t^r*x+t^s*y)/2 + (t^r*x-t^s*y)/2)/2 = t^r*x/2 := by ring
  have hm : ((t^r*x+t^s*y)/2 - (t^r*x-t^s*y)/2)/2 = t^s*y/2 := by ring
  rw [hp,hm,sin_eq_mul_sinc (t^r*x/2),sin_eq_mul_sinc (t^s*y/2),pow_add]
  ring

theorem polar_product_real {ι : Type*} [Fintype ι] (A θ : ι → ℝ) :
    (∏ i, (A i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)).re =
      (∏ i, A i) * Real.cos (∑ i, θ i) := by
  rw [Finset.prod_mul_distrib,← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum,
    ← Complex.ofReal_prod,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

end GapLaw
