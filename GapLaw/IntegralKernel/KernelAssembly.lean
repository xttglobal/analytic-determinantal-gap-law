/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.AnalyticCover
import GapLaw.IntegralKernel.RectanglePartition
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BigOperators
namespace GapLaw.IntegralKernel.KernelAssembly
open Foundations Foundations.HilbertTrace
variable {μ : Measure ℝ}

/-- Proof data for the integral action and diagonal of a nuclear map. -/
structure Realizes (K : ℝ → ℝ → ℂ) (A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ)) : Prop where
  action : ∀ u : Lp ℂ 2 μ, ∀ᵐ x ∂μ,
    Integrable (fun y => K x y*u y) μ ∧
    (A.toContinuousLinearMap u) x=∫ y, K x y*u y ∂μ
  diagonal : Integrable (fun x => K x x) μ
  trace_eq : trace A=∫ x, K x x ∂μ

lemma realizes_zero : Realizes (μ:=μ) (fun _ _ => 0) 0 := by
  constructor
  · intro u
    filter_upwards [Lp.coeFn_zero ℂ (2:ENNReal) μ] with x hx
    simp only [NuclearMap.toContinuousLinearMap_zero,zero_apply]
    simpa only [zero_mul,integral_zero,Pi.zero_apply,hx] using
      (show Integrable (fun _ : ℝ => (0:ℂ)) μ ∧ (0:ℂ)=0 from ⟨integrable_zero _ _ _,rfl⟩)
  · exact integrable_zero _ _ _
  · simp

/-- Finite assembly proves both operator action and trace for the sum kernel. -/
theorem realizes_sum {ι : Type*} [Fintype ι]
    (K : ι → ℝ → ℝ → ℂ) (A : ι → NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (h : ∀ i, Realizes (μ:=μ) (K i) (A i)) :
    Realizes (μ:=μ) (fun x y => ∑ i, K i x y) (∑ i, A i) := by
  classical
  constructor
  · intro u
    have hop : (∑ i, A i).toContinuousLinearMap u=∑ i, (A i).toContinuousLinearMap u := by
      rw [NuclearMap.toContinuousLinearMap_sum]
      simp only [sum_apply]
    rw [hop]
    filter_upwards [ae_all_iff.mpr (fun i => (h i).action u),
      Lp.coeFn_finsetSum Finset.univ (fun i => (A i).toContinuousLinearMap u)]
      with x hx hs
    constructor
    · simp only [Finset.sum_mul]
      exact integrable_finsetSum Finset.univ (fun i _ => (hx i).1)
    · rw [hs]
      simp only [Finset.sum_apply,Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => (hx i).1)]
      exact Finset.sum_congr rfl (fun i _ => (hx i).2)
  · exact integrable_finsetSum Finset.univ (fun i _ => (h i).diagonal)
  · rw [map_sum]
    simp only [(fun i => (h i).trace_eq)]
    exact (integral_finsetSum _ (fun i _ => (h i).diagonal)).symm

/-- Compact analytic kernels have nuclear integral realizations. Separated
coefficient masses and diagonal integrability hold on each analytic patch;
the finite analytic cover and measurable partition are constructed here. -/
theorem compact_nuclear_kernel [IsFiniteMeasure μ]
    (f : ℝ × ℝ → ℂ) (I J : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J)
    (hf : ∀ z∈I ×ˢ J, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ),
      Realizes (μ:=μ) (PolynomialFeatures.rectangle f I J) A := by
  classical
  obtain ⟨Q,hQ⟩ := AnalyticCover.finite_cover f I J hI hJ hf
  let C : Q → Set ℝ := fun P => P.val.horizontal
  let D : Q → Set ℝ := fun P => P.val.vertical
  let S : Finset Q × Finset Q → Set ℝ := fun c => RectanglePartition.atom I C c.1
  let T : Finset Q × Finset Q → Set ℝ := fun c => RectanglePartition.atom J D c.2
  have hcover : ∀ x∈I, ∀ y∈J, ∃ j : Q, x∈C j ∧ y∈D j := by
    intro x hx y hy
    obtain ⟨P,hP,hxP,hyP⟩ := hQ x hx y hy
    exact ⟨⟨P,hP⟩,hxP,hyP⟩
  have hS (c : Finset Q × Finset Q) : MeasurableSet (S c) :=
    RectanglePartition.atom_measurable I C c.1 hI.isClosed.measurableSet
      (fun _ => measurableSet_Ioo)
  have hT (c : Finset Q × Finset Q) : MeasurableSet (T c) :=
    RectanglePartition.atom_measurable J D c.2 hJ.isClosed.measurableSet
      (fun _ => measurableSet_Ioo)
  have hcell : ∀ c : Finset Q × Finset Q,
      ∃ A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ),
        Realizes (μ:=μ) (PolynomialFeatures.rectangle f (S c) (T c)) A := by
    intro c
    by_cases hs : (S c).Nonempty
    · by_cases ht : (T c).Nonempty
      · obtain ⟨P,hSP,hTP⟩ := RectanglePartition.cell_subordinate I J C D hcover c.1 c.2 hs ht
        have hBS : S c⊆Set.Icc (P.val.a-P.val.r) (P.val.a+P.val.r) :=
          hSP.trans Set.Ioo_subset_Icc_self
        have hBT : T c⊆Set.Icc (P.val.b-P.val.r) (P.val.b+P.val.r) :=
          hTP.trans Set.Ioo_subset_Icc_self
        refine ⟨PolynomialFeatures.operator (μ:=μ) (S c) (T c) (hS c) (hT c)
          P.val.a P.val.b P.val.r hBS hBT P.val.p,?_⟩
        exact ⟨PolynomialFeatures.integral_action f P.val.p P.val.a P.val.b P.val.R
            P.val.analytic P.val.r P.val.small (S c) (T c) (hS c) (hT c) hBS hBT,
          PolynomialFeatures.diagonal_integrable f P.val.p P.val.a P.val.b P.val.R
            P.val.analytic P.val.r P.val.small (S c) (T c) (hS c) (hT c) hBS hBT,
          PolynomialFeatures.trace_diagonal f P.val.p P.val.a P.val.b P.val.R
            P.val.analytic P.val.r P.val.small (S c) (T c) (hS c) (hT c) hBS hBT⟩
      · have htempty : T c=∅ := Set.not_nonempty_iff_eq_empty.mp ht
        have he : PolynomialFeatures.rectangle f (S c) (T c)=(fun _ _ => 0) := by
          funext x y
          simp [PolynomialFeatures.rectangle,htempty]
        exact ⟨0,he.symm ▸ realizes_zero⟩
    · have hsempty : S c=∅ := Set.not_nonempty_iff_eq_empty.mp hs
      have he : PolynomialFeatures.rectangle f (S c) (T c)=(fun _ _ => 0) := by
        funext x y
        simp [PolynomialFeatures.rectangle,hsempty]
      exact ⟨0,he.symm ▸ realizes_zero⟩
  choose A hA using hcell
  have hsum := realizes_sum (fun c => PolynomialFeatures.rectangle f (S c) (T c)) A hA
  have he : (fun x y => ∑ c : Finset Q × Finset Q,
      PolynomialFeatures.rectangle f (S c) (T c) x y)=PolynomialFeatures.rectangle f I J := by
    funext x y
    rw [Fintype.sum_prod_type]
    exact RectanglePartition.sum_rectangles I J C D f x y
  rw [he] at hsum
  exact ⟨∑ c, A c,hsum⟩

/-- The Lebesgue operator on a compact real set uses the original,
uncut kernel. Compactness proves finite restricted measure here. -/
theorem restricted_nuclear_kernel (f : ℝ × ℝ → ℂ) (I : Set ℝ)
    (hI : IsCompact I) (hf : ∀ z∈I ×ˢ I, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 (volume.restrict I)) (Lp ℂ 2 (volume.restrict I)),
      Realizes (μ:=volume.restrict I) (fun x y => f (x,y)) A := by
  letI : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr hI.measure_lt_top.ne
  obtain ⟨A,hA⟩ := compact_nuclear_kernel (μ:=volume.restrict I) f I I hI hI hf
  have hmem : ∀ᵐ x ∂volume.restrict I, x∈I := ae_restrict_mem hI.isClosed.measurableSet
  have hdiag : (fun x => PolynomialFeatures.rectangle f I I x x)=ᵐ[volume.restrict I]
      (fun x => f (x,x)) := by
    filter_upwards [hmem] with x hx
    simp [PolynomialFeatures.rectangle,hx]
  refine ⟨A,?_,hA.diagonal.congr hdiag,hA.trace_eq.trans (integral_congr_ae hdiag)⟩
  intro u
  filter_upwards [hmem,hA.action u] with x hx hu
  have he : (fun y => PolynomialFeatures.rectangle f I I x y*u y)=ᵐ[volume.restrict I]
      (fun y => f (x,y)*u y) := by
    filter_upwards [hmem] with y hy
    simp [PolynomialFeatures.rectangle,hx,hy]
  exact ⟨hu.1.congr he,hu.2.trans (integral_congr_ae he)⟩
end GapLaw.IntegralKernel.KernelAssembly
