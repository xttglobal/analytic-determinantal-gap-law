/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.TransverseJet
import GapLaw.Comparison

noncomputable section
open Set Filter MeasureTheory

namespace GapLaw

/-- The full observation-to-kernel implication, including both possible
analytic gauges, for any fixed nonzero real coupling. -/
theorem ShortData.equivalent {U : Set ℝ} {K L : Kernel} {κ : ℝ}
    (he : ShortData U K L κ) (hκ : κ ≠ 0) (hU : IsOpen U) (hc : IsPreconnected U)
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L) : EquivalentOn U K L := by
  apply he.equivalent_of_comparison hκ hU hc hK hL
  intro X Y hX hY hxy diag a ha e r s M
  exact ⟨fun hev he₀ _ _ hlt => M.exclude_magnitude hxy hU ha hX hY hκ diag hlt hev he₀,
    fun hr hs hr₃ hs₃ _ hlt => M.exclude_phase hxy hU ha hX hY hκ diag hlt hr hs hr₃ hs₃⟩

theorem shortData_iff_equivalent {U : Set ℝ} {K L : Kernel} {κ : ℝ}
    (hκ : κ ≠ 0) (hU : IsOpen U) (hc : IsPreconnected U)
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L) :
    ShortData U K L κ ↔ EquivalentOn U K L :=
  ⟨fun h => h.equivalent hκ hU hc hK hL, fun h => h.shortData hU κ⟩

/-- One fixed independent thinning and all sufficiently short intervals at each
anchor suffice to determine the law of an analytic determinantal process. -/
theorem law_eq_of_short_observations {U : Set ℝ} {K L : Kernel}
    {μ ν : Measure (Configuration U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1) (hU : IsOpen U) (hc : IsPreconnected U)
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    (hμ : CountMoments μ K) (hν : CountMoments ν L) (he : SameObservations μ ν κ) : μ = ν := by
  have data := (observations_iff_shortData hμ hν hK.analytic hL.analytic hκ hκ').mp he
  exact law_eq_of_equivalent hK.analytic hL.analytic hμ hν (data.equivalent hκ.ne' hU hc hK hL)

theorem shortData_iff_differentialTest {U : Set ℝ} {K L : Kernel} {κ : ℝ}
    (hκ : κ ≠ 0) (hU : IsOpen U) (hc : IsPreconnected U)
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L) :
    ShortData U K L κ ↔ DifferentialTest U K L ∨ DifferentialTest U K (transpose L) :=
  (shortData_iff_equivalent hκ hU hc hK hL).trans
    (equivalent_iff_differentialTest hU hc.ordConnected hK hL)

end GapLaw

namespace GapLaw

/-- The single observed coupling determines every determinant on every
relatively compact measurable set (indeed, equality of the series holds on
every measurable subset). -/
theorem ShortData.measurable_det_eq {U : Set ℝ} {K L : Kernel} {κ : ℝ}
    (he : ShortData U K L κ) (hκ : κ ≠ 0) (hU : IsOpen U) (hc : IsPreconnected U)
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    {B : Set ℝ} (hB : MeasurableSet B) (hBU : B ⊆ U) (t : ℂ) :
    compactDet K B t = compactDet L B t :=
  (he.equivalent hκ hU hc hK hL).det_eq hB hBU t

end GapLaw
