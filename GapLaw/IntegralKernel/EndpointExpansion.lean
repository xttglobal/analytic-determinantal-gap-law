/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.AnalyticSeparation
import Mathlib.Algebra.BigOperators.Ring.Finset
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace GapLaw.IntegralKernel.EndpointExpansion
variable {n : ℕ}

lemma selected_product (S U : Finset (Fin n)) (u v : ℝ) :
    (∏ i∈U, if i∈S then u else v)=
      u^(S∩U).card*v^(Sᶜ∩U).card := by
  classical
  rw [Finset.prod_ite]
  have h1 : U.filter (fun i => i∈S)=S∩U := by ext i; simp [and_comm]
  have h2 : U.filter (fun i => i∉S)=Sᶜ∩U := by ext i; simp [and_comm]
  rw [h1,h2]
  simp only [Finset.prod_const]

/-- Exact affine expansion into fixed unit-interval monomial features. -/
theorem product_affine (S : Finset (Fin n)) (h t u v : ℝ) :
    (∏ i : Fin n, (h+t*(if i∈S then u else v)))=
      ∑ U : Finset (Fin n),
        (t^U.card*h^(n-U.card))*(u^(S∩U).card*v^(Sᶜ∩U).card) := by
  classical
  have he : (fun i : Fin n => h+t*(if i∈S then u else v))=
      (fun i : Fin n => t*(if i∈S then u else v)+h) := by
    funext i
    exact add_comm _ _
  rw [he,Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.prod_mul_distrib,selected_product]
  simp only [Finset.prod_const,Finset.card_compl,Fintype.card_fin]
  ring

/-- Analytic multilinear coefficients have a finite endpoint-feature
expansion, with degree-zero and coincident-coordinate cases included. -/
theorem expansion
    (P : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℂ) (h t u v : ℝ) :
    P (fun _ => (h+t*u,h+t*v))=
      ∑ S : Finset (Fin n), ∑ U : Finset (Fin n),
        ((t^U.card*h^(n-U.card))*(u^(S∩U).card*v^(Sᶜ∩U).card)) •
          AnalyticSeparation.coefficient P S := by
  classical
  rw [AnalyticSeparation.expansion]
  apply Finset.sum_congr rfl
  intro S _
  have hs : (h+t*u)^S.card*(h+t*v)^(n-S.card)=
      ∑ U : Finset (Fin n),
        (t^U.card*h^(n-U.card))*(u^(S∩U).card*v^(Sᶜ∩U).card) := by
    rw [← AnalyticSeparation.coordinate_product]
    have he : (fun i : Fin n => if i∈S then h+t*u else h+t*v)=
        (fun i : Fin n => h+t*(if i∈S then u else v)) := by
      funext i
      by_cases hi : i∈S <;> simp [hi]
    rw [he,product_affine]
  rw [hs,Finset.sum_smul]

end GapLaw.IntegralKernel.EndpointExpansion
