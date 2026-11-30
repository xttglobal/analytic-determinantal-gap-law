/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace GapLaw.IntegralKernel.RectanglePartition
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def atom (I : Set ℝ) (C : ι → Set ℝ) (s : Finset ι) : Set ℝ :=
  I ∩ ⋂ j, if j∈s then C j else (C j)ᶜ

omit [Fintype ι] in
lemma mem_atom (I : Set ℝ) (C : ι → Set ℝ) (s : Finset ι) (x : ℝ) :
    x∈atom I C s ↔ x∈I ∧ ∀ j, (j∈s ↔ x∈C j) := by
  simp only [atom,Set.mem_inter_iff,Set.mem_iInter]
  constructor
  · rintro ⟨hx,hc⟩
    refine ⟨hx,?_⟩
    intro j
    by_cases hj : j∈s <;> simpa [hj] using hc j
  · rintro ⟨hx,hc⟩
    refine ⟨hx,?_⟩
    intro j
    by_cases hj : j∈s
    · simpa [hj] using (hc j).mp hj
    · simpa [hj] using (hc j).not.mp hj

lemma atom_measurable (I : Set ℝ) (C : ι → Set ℝ) (s : Finset ι)
    (hI : MeasurableSet I) (hC : ∀ j, MeasurableSet (C j)) :
    MeasurableSet (atom I C s) := by
  apply hI.inter
  apply MeasurableSet.iInter
  intro j
  split_ifs
  · exact hC j
  · exact (hC j).compl

def signature (C : ι → Set ℝ) (x : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun j => x∈C j)

omit [DecidableEq ι] in
lemma mem_signature (C : ι → Set ℝ) (x : ℝ) (j : ι) :
    j∈signature C x ↔ x∈C j := by
  classical
  simp [signature]

lemma mem_atom_signature (I : Set ℝ) (C : ι → Set ℝ) (s : Finset ι) (x : ℝ) :
    x∈atom I C s ↔ x∈I ∧ s=signature C x := by
  rw [mem_atom]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    ext j
    exact (h j).trans (mem_signature C x j).symm
  · rintro ⟨hx,rfl⟩
    exact ⟨hx,mem_signature C x⟩

omit [Fintype ι] in
lemma atom_subset (I : Set ℝ) (C : ι → Set ℝ) (s : Finset ι) : atom I C s⊆I :=
  fun _ hx => ((mem_atom I C s _).mp hx).1

omit [Fintype ι] in
lemma atom_subset_piece (I : Set ℝ) (C : ι → Set ℝ) (s : Finset ι)
    (j : ι) (hj : j∈s) : atom I C s⊆C j :=
  fun _ hx => (((mem_atom I C s _).mp hx).2 j).mp hj

/-- Membership atoms partition a set, including empty atoms and an empty cover. -/
theorem sum_indicator (I : Set ℝ) (C : ι → Set ℝ) (F : ℝ → ℂ) (x : ℝ) :
    (∑ s : Finset ι, (atom I C s).indicator F x)=I.indicator F x := by
  classical
  by_cases hx : x∈I
  · have he : ∀ s : Finset ι, (atom I C s).indicator F x=
        if s=signature C x then F x else 0 := by
      intro s
      by_cases hs : s=signature C x <;> simp [Set.indicator,mem_atom_signature,hx,hs]
    simp_rw [he]
    simp [hx]
  · have he : ∀ s : Finset ι, (atom I C s).indicator F x=0 := by
      intro s
      apply Set.indicator_of_notMem
      intro ha
      exact hx (atom_subset I C s ha)
    simp_rw [he]
    simp [hx]

omit [Fintype ι] in
/-- A finite rectangle cover induces a disjoint rectangular partition. Every
nonempty cell lies in one of the original rectangles. -/
theorem cell_subordinate (I J : Set ℝ) (C D : ι → Set ℝ)
    (hcover : ∀ x∈I, ∀ y∈J, ∃ j, x∈C j ∧ y∈D j)
    (s t : Finset ι) (hs : (atom I C s).Nonempty) (ht : (atom J D t).Nonempty) :
    ∃ j, atom I C s⊆C j ∧ atom J D t⊆D j := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨j,hjx,hjy⟩ := hcover x (atom_subset I C s hx) y (atom_subset J D t hy)
  exact ⟨j,atom_subset_piece I C s j (((mem_atom I C s x).mp hx).2 j |>.mpr hjx),
    atom_subset_piece J D t j (((mem_atom J D t y).mp hy).2 j |>.mpr hjy)⟩

/-- The double finite sum is the original cut kernel, pointwise everywhere. -/
theorem sum_rectangles (I J : Set ℝ) (C D : ι → Set ℝ) (f : ℝ × ℝ → ℂ) (x y : ℝ) :
    (∑ s : Finset ι, ∑ t : Finset ι,
      (atom I C s).indicator
        (fun x => (atom J D t).indicator (fun y => f (x,y)) y) x)=
      I.indicator (fun x => J.indicator (fun y => f (x,y)) y) x := by
  classical
  have he : ∀ s : Finset ι,
      (∑ t : Finset ι, (atom I C s).indicator
        (fun x => (atom J D t).indicator (fun y => f (x,y)) y) x)=
      (atom I C s).indicator (fun x => J.indicator (fun y => f (x,y)) y) x := by
    intro s
    by_cases hx : x∈atom I C s
    · simp only [Set.indicator_of_mem hx]
      exact sum_indicator J D (fun y => f (x,y)) y
    · simp only [Set.indicator_of_notMem hx,Finset.sum_const_zero]
  simp_rw [he]
  exact sum_indicator I C (fun x => J.indicator (fun y => f (x,y)) y) x
end GapLaw.IntegralKernel.RectanglePartition
