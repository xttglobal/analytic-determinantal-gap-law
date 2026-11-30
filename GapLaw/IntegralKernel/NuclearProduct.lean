/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Powers
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
noncomputable section
set_option autoImplicit false
namespace GapLaw.IntegralKernel.NuclearProduct
open Foundations Foundations.Fredholm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma product_add_left (A B C : NuclearMap H H) :
    product (A+B) C=product A C+product B C := by
  apply NuclearMap.ext
  ext u
  simp [product_operator,ContinuousLinearMap.comp_apply]

lemma product_add_right (A B C : NuclearMap H H) :
    product A (B+C)=product A B+product A C := by
  apply NuclearMap.ext
  ext u
  simp [product_operator,ContinuousLinearMap.comp_apply]

lemma product_smul_left (z : ℂ) (A B : NuclearMap H H) :
    product (z • A) B=z • product A B := by
  apply NuclearMap.ext
  ext u
  simp [product_operator,ContinuousLinearMap.comp_apply]

lemma product_smul_right (z : ℂ) (A B : NuclearMap H H) :
    product A (z • B)=z • product A B := by
  apply NuclearMap.ext
  ext u
  simp [product_operator,ContinuousLinearMap.comp_apply]

/-- Composition is bilinear in the nuclear Banach space. -/
def productLinear : NuclearMap H H →ₗ[ℂ] NuclearMap H H →ₗ[ℂ] NuclearMap H H where
  toFun A :=
    { toFun := product A
      map_add' := product_add_right A
      map_smul' := fun z B => product_smul_right z A B }
  map_add' A B := by
    apply LinearMap.ext
    intro C
    exact product_add_left A B C
  map_smul' z A := by
    apply LinearMap.ext
    intro B
    exact product_smul_left z A B

lemma norm_product_le (A B : NuclearMap H H) : ‖product A B‖≤‖A‖*‖B‖ := by
  have hA : ‖A.toContinuousLinearMap‖≤‖A‖ := by
    simpa only [NuclearMap.norm_eq_nuclearGauge] using norm_le_nuclearGauge A.nuclear
  exact (norm_product_le_left A B).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg B))

/-- The nuclear product is a bounded complex bilinear map. -/
def productCLM : NuclearMap H H →L[ℂ] NuclearMap H H →L[ℂ] NuclearMap H H :=
  productLinear.mkContinuous₂ 1 (fun A B => by
    change ‖product A B‖≤1*‖A‖*‖B‖
    simpa only [one_mul] using norm_product_le A B)

@[simp] lemma productCLM_apply (A B : NuclearMap H H) : productCLM A B=product A B := rfl

lemma norm_productCLM_le : ‖productCLM (H:=H)‖≤1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

lemma product_assoc (A B C : NuclearMap H H) :
    product (product A B) C=product A (product B C) := by
  apply NuclearMap.ext
  ext u
  rfl

variable {n : ℕ}

/-- Postcomposition of a fixed multilinear map is a continuous linear
map of the postcomposing operator, with its operator-norm bound. -/
def postcomposeMultilinear (p : ContinuousMultilinearMap ℂ
    (fun _ : Fin n => NuclearMap H H) (NuclearMap H H)) :
    (NuclearMap H H →L[ℂ] NuclearMap H H) →L[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin n => NuclearMap H H) (NuclearMap H H) :=
  LinearMap.mkContinuous
    { toFun := fun B => B.compContinuousMultilinearMap p
      map_add' := by intros; ext v; rfl
      map_smul' := by intros; ext v; rfl }
    ‖p‖ (fun B => (ContinuousLinearMap.norm_compContinuousMultilinearMap_le B p).trans_eq
      (mul_comm _ _))

@[simp] lemma postcomposeMultilinear_apply (p : ContinuousMultilinearMap ℂ
    (fun _ : Fin n => NuclearMap H H) (NuclearMap H H))
    (B : NuclearMap H H →L[ℂ] NuclearMap H H) :
    postcomposeMultilinear p B=B.compContinuousMultilinearMap p := rfl

lemma norm_postcomposeMultilinear_le (p : ContinuousMultilinearMap ℂ
    (fun _ : Fin n => NuclearMap H H) (NuclearMap H H)) :
    ‖postcomposeMultilinear p‖≤‖p‖ := by
  apply LinearMap.mkContinuous_norm_le
  exact norm_nonneg p

/-- Ordered nuclear products as continuous multilinear maps.
The n-th entry has n+1 factors, so no identity operator is needed in the nuclear ideal. -/
def orderedProduct : (n : ℕ) → ContinuousMultilinearMap ℂ
    (fun _ : Fin (n+1) => NuclearMap H H) (NuclearMap H H)
  | 0 => ContinuousMultilinearMap.ofSubsingleton ℂ (NuclearMap H H)
      (NuclearMap H H) (0 : Fin 1) (ContinuousLinearMap.id ℂ (NuclearMap H H))
  | n+1 => ((postcomposeMultilinear (orderedProduct n)).comp productCLM).uncurryLeft

lemma norm_orderedProduct_le (n : ℕ) : ‖orderedProduct (H:=H) n‖≤1 := by
  induction n with
  | zero => exact ContinuousMultilinearMap.norm_ofSubsingleton_id_le _ _ _
  | succ n ih =>
    rw [orderedProduct,ContinuousLinearMap.uncurryLeft_norm]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact mul_le_one₀ (norm_postcomposeMultilinear_le _ |>.trans ih)
      (norm_nonneg _) norm_productCLM_le

lemma orderedProduct_diagonal (A : NuclearMap H H) (n : ℕ) :
    orderedProduct n (fun _ => A)=positivePower A n := by
  induction n with
  | zero => simp [orderedProduct,positivePower_zero]
  | succ n ih =>
    change product A (orderedProduct n (fun _ => A))=positivePower A (n+1)
    rw [ih]
    apply NuclearMap.ext
    simp only [product_operator,positivePower_operator]
    change A.toContinuousLinearMap*A.toContinuousLinearMap^(n+1)=
      A.toContinuousLinearMap^((n+1)+1)
    exact (pow_succ' _ _).symm

end GapLaw.IntegralKernel.NuclearProduct
