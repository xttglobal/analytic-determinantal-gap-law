/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.Kernel

/-! Operator determinants on sets measurable in the Lebesgue completion. -/
noncomputable section
namespace GapLaw
open Set MeasureTheory GapLaw.IntegralKernel
open Foundations Foundations.Fredholm

/-- Changing a window on a Lebesgue-null set leaves all minor integrals unchanged. -/
theorem compactDet_congr_ae (K : Kernel) {B C : Set ℝ} (h : B =ᵐ[volume] C) (z : ℂ) :
    compactDet K B z = compactDet K C z := by
  unfold compactDet
  apply tsum_congr
  intro n
  have hp : (univ.pi fun _ : Fin n => B) =ᵐ[volume] (univ.pi fun _ : Fin n => C) := by
    rw [volume_pi]
    exact Measure.ae_eq_set_pi (fun _ _ => h)
  rw [Measure.restrict_congr_set hp]

/-- The raw determinant in the paper uses the open interval. Its
value agrees with the closed-interval representation at every coupling. -/
theorem compactDet_Ioo_eq_Icc (K : Kernel) (a b : ℝ) (z : ℂ) :
    compactDet K (Ioo a b) z = compactDet K (Icc a b) z :=
  compactDet_congr_ae K Ioo_ae_eq_Icc z

theorem shortData_iff_open_windows (U : Set ℝ) (K L : Kernel) (κ : ℝ) :
    ShortData U K L κ ↔ ∀ a ∈ U, ∃ δ > (0:ℝ), ∀ t, 0<t → t<δ →
      Icc a (a+t) ⊆ U ∧ compactDet K (Ioo a (a+t)) κ = compactDet L (Ioo a (a+t)) κ := by
  simp only [ShortData,compactDet_Ioo_eq_Icc]

/-- Equality on relatively compact windows includes every set in the completion
of the Borel sigma algebra for Lebesgue measure. -/
theorem EquivalentOn.det_eq_of_nullMeasurable {U : Set ℝ} {K L : Kernel} (he : EquivalentOn U K L)
    {B : Set ℝ} (hB : NullMeasurableSet B volume) (hBU : B ⊆ U) (z : ℂ) :
    compactDet K B z = compactDet L B z := by
  obtain ⟨C,hCB,hC,h⟩ := hB.exists_measurable_subset_ae_eq
  exact (compactDet_congr_ae K h z).symm.trans ((he.det_eq hC (hCB.trans hBU) z).trans
    (compactDet_congr_ae L h z))

/-- The nuclear realization holds on the Lebesgue L² space of the completed
window itself, for every complex coupling. -/
theorem restrictedDet_realized_of_nullMeasurable (K : Kernel) {B : Set ℝ}
    (hB : NullMeasurableSet B volume) (hc : IsCompact (closure B))
    (hK : AnalyticOnNhd ℝ K (closure B ×ˢ closure B)) :
    ∃ A : NuclearMap (Lp ℂ 2 (volume.restrict B)) (Lp ℂ 2 (volume.restrict B)),
      KernelAssembly.Realizes (μ := volume.restrict B) (fun x y => K (x,y)) A ∧
      ∀ z : ℂ, compactDet K B z = fredholmDet A (-z) := by
  obtain ⟨C,hCB,hC,h⟩ := hB.exists_measurable_subset_ae_eq
  have hcl := closure_mono hCB
  rw [← Measure.restrict_congr_set h]
  obtain ⟨A,hA,hd⟩ := restrictedDet_realized K hC (hc.of_isClosed_subset isClosed_closure hcl)
    (hK.mono (Set.prod_mono hcl hcl))
  exact ⟨A,hA,fun z => (compactDet_congr_ae K h z).symm.trans (hd z)⟩

end GapLaw
