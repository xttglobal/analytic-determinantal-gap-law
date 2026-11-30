/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.SmoothExampleStates

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace GapLaw.SmoothExample

private local instance : IsProbabilityMeasure intervalMeasure :=
  ⟨by norm_num [intervalMeasure,Real.volume_Ioo]⟩

/-- Expectation under the finite Janossy law, including integrability on
the configuration sigma algebra. Coincident ordered draws are negligible. -/
theorem janossy_expectation {w : ℝ → ℝ} (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1/2)
    (F : state → ℝ) (u : ℝ → ℝ) (v : ℝ × ℝ → ℝ)
    (h1 : ∀ x, F (oneConfig x) = u x)
    (h2 : ∀ p : ℝ × ℝ, p.1 ≠ p.2 → F (twoConfig p) = v p)
    (hu : Measurable u) (hv : Measurable v)
    (hui : Integrable (fun x => u x * oneDensity w x) intervalMeasure)
    (hvi : Integrable (fun p => v p * pairDensity w p) pairMeasure) :
    Integrable F (law w) ∧ ∫ X, F X ∂law w =
      emptyMass w * F emptyConfig + (∫ x, u x * oneDensity w x ∂intervalMeasure) +
      ∫ p, v p * pairDensity w p ∂pairMeasure := by
  letI := state_separated
  letI := MeasurableSpace.measurableSingletonClass_of_countablySeparated (α := state)
  have hm := measurable_under_draws w (F := F) (by
    simp only [h1]; exact hu.comp measurable_subtype_coe) (by
    have hh (p : {p : ℝ × ℝ // p.1 ∈ domain ∧ p.2 ∈ domain ∧ p.1 < p.2}) :=
      h2 p.val p.property.2.2.ne
    simp only [hh]; exact hv.comp measurable_subtype_coe)
  have h2e : (fun p => F (twoConfig p) * pairDensity w p) =ᵐ[pairMeasure]
      (fun p => v p * pairDensity w p) := ae_generic_pair.mono (fun p hp => by simp only [h2 p hp.2.2])
  have m1 := (measurable_oneDensity hw).ennreal_ofReal
  have m2 := (measurable_pairDensity hw).ennreal_ofReal
  have e1 (x : ℝ) := ENNReal.toReal_ofReal (one_bounds hb x).1
  have e2 (p : ℝ × ℝ) := ENNReal.toReal_ofReal (pair_bounds hb p).1
  have j0 : Integrable F (ENNReal.ofReal (emptyMass w) • Measure.dirac emptyConfig) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have j1 := (integrable_map_measure hm.1 measurable_one.aemeasurable).mpr
    ((integrable_withDensity_iff m1 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
      (by simpa only [Function.comp_apply,h1,e1] using hui))
  have j2 := (integrable_map_measure hm.2 measurable_two.aemeasurable).mpr
    ((integrable_withDensity_iff m2 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
      (by simpa only [Function.comp_apply,e2] using hvi.congr h2e.symm))
  refine ⟨(j0.add_measure j1).add_measure j2,?_⟩
  unfold law
  rw [integral_add_measure (j0.add_measure j1) j2,integral_add_measure j0 j1,
    integral_smul_measure,integral_dirac,integral_map measurable_one.aemeasurable hm.1,
    integral_map measurable_two.aemeasurable hm.2,
    integral_withDensity_eq_integral_toReal_smul m1 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul m2 (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (empty_nonneg hb),e1,e2,h1,smul_eq_mul]
  simpa only [mul_comm] using congrArg (fun s => emptyMass w * F emptyConfig +
    (∫ x, u x * oneDensity w x ∂intervalMeasure) + s) (integral_congr_ae h2e)

open Classical in
def member (B : Set ℝ) (x : ℝ) : ℕ := if x ∈ B then 1 else 0

theorem measurable_member {B : Set ℝ} (hB : MeasurableSet B) : Measurable (member B) :=
  Measurable.ite hB measurable_const measurable_const

theorem count_one {B : Set ℝ} (hB : B ⊆ domain) (x : ℝ) :
    count B (oneConfig x) = member B x := by
  classical
  simp only [count,oneConfig,configuration,Finset.coe_singleton,inter_assoc,inter_eq_right.mpr hB]
  by_cases hx : x ∈ B <;> simp [member,hx]

theorem count_two {B : Set ℝ} (hB : B ⊆ domain) (p : ℝ × ℝ) (hne : p.1 ≠ p.2) :
    count B (twoConfig p) = member B p.1 + member B p.2 := by
  classical
  simp only [count,twoConfig,configuration,Finset.coe_insert,Finset.coe_singleton,
    inter_assoc,inter_eq_right.mpr hB]
  by_cases hx : p.1 ∈ B <;> by_cases hy : p.2 ∈ B <;>
    simp [member,hx,hy,Set.insert_inter_of_mem,Set.insert_inter_of_notMem,Set.ncard_pair hne]

theorem count_empty (B : Set ℝ) : count B emptyConfig = 0 := by
  simp [emptyConfig,configuration,count]

end GapLaw.SmoothExample
