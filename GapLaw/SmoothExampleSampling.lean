/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.SmoothExampleOperator

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace GapLaw.SmoothExample

abbrev domain : Set ℝ := Ioo 0 1
abbrev state := Configuration domain
abbrev pairMeasure := intervalMeasure.prod intervalMeasure

private local instance : IsProbabilityMeasure intervalMeasure :=
  ⟨by norm_num [intervalMeasure,Real.volume_Ioo]⟩

/-- A finite list of locations produces a simple configuration in the interval. -/
def configuration (s : Finset ℝ) : state where
  points := (s : Set ℝ) ∩ domain
  within_domain := inter_subset_right
  finite_compact B _ _ := (s.finite_toSet.inter_of_left _).inter_of_left B

def emptyConfig : state := configuration ∅
def oneConfig (x : ℝ) : state := configuration {x}
def twoConfig (p : ℝ × ℝ) : state := configuration {p.1,p.2}

theorem empty_avoids (B : Set ℝ) : emptyConfig ∈ avoid B := by
  simp [emptyConfig,configuration,avoid]

theorem one_avoids {B : Set ℝ} (hB : B ⊆ domain) (x : ℝ) :
    oneConfig x ∈ avoid B ↔ x ∉ B := by
  simp only [oneConfig,configuration,avoid,Set.mem_setOf_eq,Finset.coe_singleton]
  rw [inter_assoc,inter_eq_right.mpr hB]
  simp

theorem two_avoids {B : Set ℝ} (hB : B ⊆ domain) (p : ℝ × ℝ) :
    twoConfig p ∈ avoid B ↔ p.1 ∉ B ∧ p.2 ∉ B := by
  simp only [twoConfig,configuration,avoid,Set.mem_setOf_eq,Finset.coe_insert,Finset.coe_singleton]
  rw [inter_assoc,inter_eq_right.mpr hB]
  simp [← disjoint_iff_inter_eq_empty]

theorem measurable_one : Measurable oneConfig := by
  apply measurable_generateFrom
  rintro _ ⟨B,hB,hc,rfl⟩
  have he : oneConfig ⁻¹' avoid B = Bᶜ := Set.ext (one_avoids hB)
  rw [he]
  exact hc.isClosed.measurableSet.compl

theorem measurable_two : Measurable twoConfig := by
  apply measurable_generateFrom
  rintro _ ⟨B,hB,hc,rfl⟩
  have he : twoConfig ⁻¹' avoid B = Bᶜ ×ˢ Bᶜ := Set.ext (two_avoids hB)
  rw [he]
  exact hc.isClosed.measurableSet.compl.prod hc.isClosed.measurableSet.compl

/-- Half the two-point determinant, accounting for the two orders of a pair. -/
def pairDensity (w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (w p.1 - w p.2)^2/32

def diagonalDensity (w : ℝ → ℝ) (x : ℝ) : ℝ := (1 + (w x)^2)/4

/-- Janossy density of a configuration with exactly one point. -/
def oneDensity (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  diagonalDensity w x - 2 * ∫ y, pairDensity w (x,y) ∂intervalMeasure

def emptyMass (w : ℝ → ℝ) : ℝ :=
  1 - ∫ x, oneDensity w x ∂intervalMeasure - ∫ p, pairDensity w p ∂pairMeasure

theorem pair_bounds {w : ℝ → ℝ} (hb : ∀ x, |w x| ≤ 1/2) (p : ℝ × ℝ) :
    0 ≤ pairDensity w p ∧ pairDensity w p ≤ 1/32 := by
  have ha := abs_le.mp (hb p.1)
  have hc := abs_le.mp (hb p.2)
  dsimp [pairDensity]
  refine ⟨by positivity,?_⟩
  nlinarith [mul_nonneg
    (show 0 ≤ 1+(w p.1 - w p.2) by linarith) (show 0 ≤ 1-(w p.1 - w p.2) by linarith)]

theorem measurable_pairDensity {w : ℝ → ℝ} (hw : Continuous w) : Measurable (pairDensity w) :=
  (by unfold pairDensity; fun_prop : Continuous (pairDensity w)).measurable

theorem measurable_oneDensity {w : ℝ → ℝ} (hw : Continuous w) : Measurable (oneDensity w) := by
  have hm := (measurable_pairDensity hw).stronglyMeasurable.integral_prod_right'
    (ν := intervalMeasure)
  exact ((by unfold diagonalDensity; fun_prop : Continuous (diagonalDensity w)).measurable).sub
    (measurable_const.mul hm.measurable)

theorem integrable_of_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {h : X → ℝ} (hm : Measurable h) {C : ℝ}
    (hb : ∀ x, 0 ≤ h x ∧ h x ≤ C) : Integrable h μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hb x).1] using (hb x).2)

private theorem mass_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {h : X → ℝ} {C : ℝ} (hb : ∀ x, 0 ≤ h x ∧ h x ≤ C) :
    0 ≤ ∫ x, h x ∂μ ∧ ∫ x, h x ∂μ ≤ C :=
  ⟨integral_nonneg (fun x => (hb x).1),by
    simpa using integral_mono_of_nonneg (ae_of_all μ fun x => (hb x).1)
      (integrable_const C) (ae_of_all μ fun x => (hb x).2)⟩

theorem one_bounds {w : ℝ → ℝ} (hb : ∀ x, |w x| ≤ 1/2) (x : ℝ) :
    0 ≤ oneDensity w x ∧ oneDensity w x ≤ 5/16 := by
  have hi := mass_bound (μ := intervalMeasure) (fun y => pair_bounds hb (x,y))
  have hw := abs_le.mp (hb x)
  dsimp [oneDensity,diagonalDensity]
  constructor
  · nlinarith [sq_nonneg (w x)]
  · nlinarith [mul_nonneg (show 0 ≤ 1/2+w x by linarith) (show 0 ≤ 1/2-w x by linarith)]

theorem empty_nonneg {w : ℝ → ℝ} (hb : ∀ x, |w x| ≤ 1/2) : 0 ≤ emptyMass w := by
  have h1 := (mass_bound (μ := intervalMeasure) (one_bounds hb)).2
  have h2 := (mass_bound (μ := pairMeasure) (pair_bounds hb)).2
  unfold emptyMass
  linarith

/-- Explicit Janossy law on subsets of the open unit interval. -/
def law (w : ℝ → ℝ) : Measure state :=
  ENNReal.ofReal (emptyMass w) • Measure.dirac emptyConfig +
    (intervalMeasure.withDensity (fun x => ENNReal.ofReal (oneDensity w x))).map oneConfig +
    (pairMeasure.withDensity (fun p => ENNReal.ofReal (pairDensity w p))).map twoConfig

theorem probability_law {w : ℝ → ℝ} (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1/2) :
    IsProbabilityMeasure (law w) := by
  constructor
  have h1 := integrable_of_bounds (μ := intervalMeasure) (measurable_oneDensity hw) (one_bounds hb)
  have h2 := integrable_of_bounds (μ := pairMeasure) (measurable_pairDensity hw) (pair_bounds hb)
  have h1' := (mass_bound (μ := intervalMeasure) (one_bounds hb)).1
  have h2' := (mass_bound (μ := pairMeasure) (pair_bounds hb)).1
  simp only [law,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul,mul_one,Measure.map_apply measurable_one MeasurableSet.univ,
    Measure.map_apply measurable_two MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => (one_bounds hb x).1),
    ← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun p => (pair_bounds hb p).1),
    ← ENNReal.ofReal_add (empty_nonneg hb) h1',
    ← ENNReal.ofReal_add (add_nonneg (empty_nonneg hb) h1') h2']
  simp [emptyMass]
  ring

end GapLaw.SmoothExample
