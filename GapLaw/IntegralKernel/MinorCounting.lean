/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.Andreief
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace GapLaw.IntegralKernel.MinorCounting
variable {ι η : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

omit [Fintype ι] [DecidableEq ι] in
/-- Repeated feature selections have zero selected Gram determinant. -/
lemma selected_noninjective_zero (C : Matrix ι ι ℂ) (p : η → ι)
    (hp : ¬Function.Injective p) : Matrix.det (C.submatrix p p)=0 := by
  classical
  rw [Function.Injective] at hp
  push Not at hp
  obtain ⟨a,b,hab,hne⟩ := hp
  apply Matrix.det_zero_of_row_eq hne
  ext j
  simp only [Matrix.submatrix_apply,hab]

omit [Fintype ι] in
/-- An injective selected matrix is the principal minor of its finite
range; reindexing both matrix coordinates preserves its determinant. -/
lemma selected_equiv_range (C : Matrix ι ι ℂ) (p : η → ι) (hp : Function.Injective p) :
    Matrix.det (C.submatrix p p)=
      Matrix.det (C.submatrix (fun x : Finset.univ.image p => x.val)
        (fun x : Finset.univ.image p => x.val)) := by
  classical
  let s := Finset.univ.image p
  let f : η → s := fun a => ⟨p a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact hp (congrArg Subtype.val hab)
    · rintro ⟨z,hz⟩
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hz
      exact ⟨a,Subtype.ext ha⟩
  let e : η ≃ s := Equiv.ofBijective f hf
  exact Matrix.det_submatrix_equiv_self e (C.submatrix (fun x : s => x.val) (fun x : s => x.val))

/-- Injective selections with a specified finite range. -/
abbrev Selections (s : Finset ι) :=
  {p : η → ι // Function.Injective p ∧ Finset.univ.image p=s}
instance selectionsFintype (s : Finset ι) : Fintype (Selections (η:=η) s) :=
  inferInstanceAs (Fintype {p : η → ι // Function.Injective p ∧ Finset.univ.image p=s})

/-- Specifying a selected range leaves exactly a bijection onto that range. -/
def selectionsEquiv (s : Finset ι) : Selections (η:=η) s ≃ (η ≃ s) where
  toFun p := Equiv.ofBijective
    (fun a => ⟨p.val a,by
      simpa only [p.prop.2] using
        (show p.val a ∈ Finset.univ.image p.val from Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)⟩)
    ⟨by
      intro a b hab
      exact p.prop.1 (congrArg Subtype.val hab),by
      rintro ⟨x,hx⟩
      rw [←p.prop.2] at hx
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx
      exact ⟨a,Subtype.ext ha⟩⟩
  invFun e := ⟨fun a => (e a).val,by
    constructor
    · intro a b hab
      exact e.injective (Subtype.ext hab)
    · ext x
      constructor
      · intro hx
        obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx
        exact ha ▸ (e a).prop
      · intro hx
        apply Finset.mem_image.mpr
        refine ⟨e.symm ⟨x,hx⟩,Finset.mem_univ _,?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  left_inv p := by
    apply Subtype.ext
    funext a
    rfl
  right_inv e := by
    apply Equiv.ext
    intro a
    rfl

/-- Each range of the correct cardinality has n! ordered selections; every
other finite range has no injective selections. -/
theorem selections_card (s : Finset ι) :
    Fintype.card (Selections (η:=η) s)=
      if s.card=Fintype.card η then (Fintype.card η).factorial else 0 := by
  classical
  rw [Fintype.card_congr (selectionsEquiv (η:=η) s)]
  by_cases hs : s.card=Fintype.card η
  · rw [if_pos hs]
    let e : η ≃ s := Fintype.equivOfCardEq (by simpa using hs.symm)
    exact Fintype.card_equiv e
  · rw [if_neg hs]
    letI : IsEmpty (η ≃ s) := ⟨fun e => hs (by simpa using (Fintype.card_congr e).symm)⟩
    exact Fintype.card_of_isEmpty

/-- Summing all ordered selections groups principal minors with the
exact factorial multiplicity, while repeated selections contribute zero. -/
theorem selected_sum (C : Matrix ι ι ℂ) :
    (∑ p : η → ι, Matrix.det (C.submatrix p p))=
      ((Fintype.card η).factorial:ℂ)*
        ∑ s∈Finset.univ.powersetCard (Fintype.card η),
          Matrix.det (C.submatrix (fun x : s => x.val) (fun x : s => x.val)) := by
  classical
  let d (s : Finset ι) := Matrix.det (C.submatrix (fun x : s => x.val) (fun x : s => x.val))
  have hp (p : η → ι) : Matrix.det (C.submatrix p p)=
      if Function.Injective p then d (Finset.univ.image p) else 0 := by
    split_ifs with h
    · exact selected_equiv_range C p h
    · exact selected_noninjective_zero C p h
  simp_rw [hp]
  rw [←Fintype.sum_fiberwise (fun p : η → ι => Finset.univ.image p)]
  have hf (s : Finset ι) :
      (∑ p : {p : η → ι // Finset.univ.image p=s},
        if Function.Injective p.val then d (Finset.univ.image p.val) else 0)=
        (Fintype.card (Selections (η:=η) s):ℂ)*d s := by
    simp only [show ∀ p : {p : η → ι // Finset.univ.image p=s}, Finset.univ.image p.val=s from fun p => p.prop]
    rw [←Finset.sum_subtype (p := fun p : η → ι => Finset.univ.image p=s)
      (Finset.univ.filter (fun p : η → ι => Finset.univ.image p=s)) (by simp)
      (fun p : η → ι => if Function.Injective p then d s else 0)]
    rw [Finset.sum_filter]
    have he : (∑ p : η → ι,
        if Finset.univ.image p=s then if Function.Injective p then d s else 0 else 0)=
        ∑ p : η → ι, if Function.Injective p ∧ Finset.univ.image p=s then d s else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h1 : Function.Injective p <;> by_cases h2 : Finset.univ.image p=s <;> simp [h1,h2]
    rw [he,←Finset.sum_filter]
    rw [Finset.sum_subtype (F := selectionsFintype (η:=η) s)
      (p := fun p : η → ι => Function.Injective p ∧ Finset.univ.image p=s)
      _ (by simp) (fun _ => d s)]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp_rw [hf,selections_card]
  simp only [Nat.cast_ite,Nat.cast_zero]
  rw [Finset.mul_sum]
  have ht : (∑ s : Finset ι, (if s.card=Fintype.card η then
      ((Fintype.card η).factorial:ℂ) else 0)*d s)=
      ∑ s : Finset ι, if s.card=Fintype.card η then ((Fintype.card η).factorial:ℂ)*d s else 0 := by
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  rw [ht,←Finset.sum_filter]
  congr 1
  ext s
  simp


open MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

omit [Fintype η] [DecidableEq η] in
/-- Every finite kernel minor integral equals its factorial times the
coefficient of the finite Gram determinant polynomial. -/
theorem kernel_minor_coefficient (v w : ι → Lp ℂ 2 μ) (n : ℕ) :
    Integrable (fun x : Fin n → α => Matrix.det
      (Matrix.of (fun a b : Fin n => L2Kernel.finiteKernel v w (x a) (x b))))
      (Measure.pi (fun _ : Fin n => μ)) ∧
    (∫ x : Fin n → α, Matrix.det
      (Matrix.of (fun a b : Fin n => L2Kernel.finiteKernel v w (x a) (x b)))
      ∂Measure.pi (fun _ : Fin n => μ))=
      (n.factorial:ℂ)*(Matrix.det
        (1+(Polynomial.X : Polynomial ℂ) •
          (FiniteCycles.gram v w).map Polynomial.C)).coeff n := by
  obtain ⟨hi,he⟩ := Andreief.kernel_minor_integral (η:=Fin n) v w
  refine ⟨hi,?_⟩
  rw [he,selected_sum,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Fintype.card_fin]

end GapLaw.IntegralKernel.MinorCounting
