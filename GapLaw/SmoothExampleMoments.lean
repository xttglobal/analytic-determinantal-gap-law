/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.SmoothExampleExpectation

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace GapLaw.SmoothExample

private local instance : IsProbabilityMeasure intervalMeasure :=
  ⟨by norm_num [intervalMeasure,Real.volume_Ioo]⟩

private theorem zero_minor (w : ℝ → ℝ) (B : Set ℝ) : minorMass (kernel w) B 0 = 1 := by
  simp [minorMass,principal,measureReal_def,volume_pi_pi]

private theorem first_minor (w : ℝ → ℝ) (B : Set ℝ) :
    minorMass (kernel w) B 1 = ((∫ x in B, diagonalDensity w x : ℝ):ℂ) := by
  have hh (x : Fin 1 → ℝ) : principal (kernel w) x = (diagonalDensity w (x default):ℂ) := by
    simp only [principal,Matrix.det_unique,Matrix.of_apply,kernel,diagonalDensity,pow_two]
  simp only [minorMass,hh,integral_complex_ofReal,volume_pi,Measure.restrict_pi_pi]
  norm_num [Nat.factorial]
  exact (measurePreserving_funUnique (volume.restrict B) (Fin 1)).integral_comp' _

private theorem second_minor (w : ℝ → ℝ) (B : Set ℝ) :
    minorMass (kernel w) B 2 = ((∫ p, pairDensity w p
      ∂(volume.restrict B).prod (volume.restrict B) : ℝ):ℂ) := by
  have hh (x : Fin 2 → ℝ) : principal (kernel w) x = ((2*pairDensity w (x 0,x 1):ℝ):ℂ) := by
    rw [pair_minor]
    congr 1
    dsimp [pairDensity]; ring
  have he := (measurePreserving_finTwoArrow (volume.restrict B)).integral_comp' (pairDensity w)
  simp only [minorMass,hh,integral_complex_ofReal,integral_const_mul,volume_pi,Measure.restrict_pi_pi]
  change (↑((2:ℕ).factorial):ℂ)⁻¹ * ↑((2:ℝ) * _) = _
  rw [show (∫ x : Fin 2 → ℝ, pairDensity w (x 0,x 1) ∂Measure.pi
    (fun _ => volume.restrict B)) = _ from he]
  norm_num [Nat.factorial]
  ring

private theorem member_le (B : Set ℝ) (x : ℝ) : member B x ≤ 1 := by
  classical
  by_cases hx : x ∈ B <;> simp [member,hx]

private def flag (B : Set ℝ) (x : ℝ) : ℝ := member B x

private theorem measurable_flag {B : Set ℝ} (h : MeasurableSet B) : Measurable (flag B) :=
  (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_member h)

private theorem flag_bounds (B : Set ℝ) (x : ℝ) : 0 ≤ flag B x ∧ flag B x ≤ 1 := by
  exact ⟨Nat.cast_nonneg _,by unfold flag; exact_mod_cast member_le B x⟩

private theorem integral_flag {μ : Measure ℝ}
    {B : Set ℝ} (hB : MeasurableSet B) (v : ℝ → ℝ) :
    (∫ x, flag B x * v x ∂μ) = ∫ x in B, v x ∂μ := by
  classical
  rw [← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ B <;> simp [flag,member,h]

private theorem samples {B : Set ℝ} (hB : MeasurableSet B) (hU : B ⊆ domain)
    {w : ℝ → ℝ} (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1/2) (n : ℕ) :
    Integrable (chooseCount (U := domain) B n) (law w) ∧
    ∫ C, chooseCount B n C ∂law w =
      emptyMass w * ((0:ℕ).choose n : ℝ) +
      (∫ x, ((member B x).choose n:ℝ) * oneDensity w x ∂intervalMeasure) +
      ∫ p : ℝ × ℝ, ((member B p.1 + member B p.2).choose n:ℝ) * pairDensity w p ∂pairMeasure := by
  let t (m : ℕ) : ℝ := m.choose n
  have ht : Measurable t := measurable_of_countable t
  have htBound {m : ℕ} (h : m ≤ 2) : ‖t m‖ ≤ (4:ℝ) := by
    have hn := Nat.choose_le_two_pow m n
    have hh : 2^m ≤ 4 := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans_eq (by decide)
    simpa [t,Real.norm_eq_abs] using (show (m.choose n : ℝ) ≤ 4 by exact_mod_cast hn.trans hh)
  have m1 := ht.comp (measurable_member hB)
  have m2 := ht.comp (((measurable_member hB).comp measurable_fst).add
    ((measurable_member hB).comp measurable_snd))
  have j1 := (integrable_of_bounds (μ := intervalMeasure) (measurable_oneDensity hw) (one_bounds hb)).bdd_mul
    m1.aestronglyMeasurable (ae_of_all _ fun x => htBound ((member_le B x).trans (by decide)))
  have j2 := (integrable_of_bounds (μ := pairMeasure) (measurable_pairDensity hw) (pair_bounds hb)).bdd_mul
    m2.aestronglyMeasurable (ae_of_all _ fun p => htBound (Nat.add_le_add (member_le B p.1) (member_le B p.2)))
  simpa only [chooseCount,count_empty] using janossy_expectation hw hb (chooseCount B n)
    (fun x => t (member B x)) (fun p => t (member B p.1 + member B p.2))
    (fun x => by simp only [chooseCount,count_one hU]; rfl)
    (fun p h => by simp only [chooseCount,count_two hU p h]; rfl) m1 m2 j1 j2

private theorem restricted_measure {B : Set ℝ} (hB : MeasurableSet B) (hU : B ⊆ domain) :
    intervalMeasure.restrict B = volume.restrict B := by
  rw [intervalMeasure,Measure.restrict_restrict hB,inter_eq_left.mpr hU]

private theorem mean_one {B : Set ℝ} (hB : MeasurableSet B) (hU : B ⊆ domain)
    {w : ℝ → ℝ} (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1/2) :
    ∫ C, chooseCount B 1 C ∂law w = ∫ x in B, diagonalDensity w x := by
  have hi := integrable_of_bounds (μ := pairMeasure) (measurable_pairDensity hw) (pair_bounds hb)
  let l (p : ℝ × ℝ) := flag B p.1 * pairDensity w p
  let r (p : ℝ × ℝ) := flag B p.2 * pairDensity w p
  have hl : Integrable l pairMeasure := hi.bdd_mul ((measurable_flag hB).comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa [Real.norm_eq_abs,abs_of_nonneg (flag_bounds B p.1).1] using (flag_bounds B p.1).2)
  have hr : Integrable r pairMeasure := hi.bdd_mul ((measurable_flag hB).comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p => by simpa [Real.norm_eq_abs,abs_of_nonneg (flag_bounds B p.2).1] using (flag_bounds B p.2).2)
  have hsym : ∀ p, r p = l p.swap := fun p => by dsimp [l,r,pairDensity]; ring
  have hswap : (∫ p, r p ∂pairMeasure) = ∫ p, l p ∂pairMeasure := by
    simp_rw [hsym]
    exact integral_prod_swap l
  have hlint : (∫ p, l p ∂pairMeasure) = ∫ x in B, ∫ y, pairDensity w (x,y) ∂intervalMeasure ∂intervalMeasure := by
    rw [integral_prod _ hl]
    simp only [l,integral_const_mul]
    exact integral_flag hB _
  have hh := (samples hB hU hw hb 1).2
  simp only [Nat.choose_one_right,Nat.cast_zero,mul_zero,zero_add,Nat.cast_add] at hh
  change _ = (∫ x, flag B x * oneDensity w x ∂intervalMeasure) +
    ∫ p, (flag B p.1 + flag B p.2)*pairDensity w p ∂pairMeasure at hh
  simp only [add_mul] at hh
  rw [integral_add hl hr,hswap,hlint,integral_flag hB] at hh
  rw [hh]
  have hj : Integrable (fun x => ∫ y, pairDensity w (x,y) ∂intervalMeasure) intervalMeasure :=
    hi.integral_prod_left
  have hd : Integrable (diagonalDensity w) intervalMeasure := by
    apply integrable_of_bounds (by unfold diagonalDensity; fun_prop) (C := 1)
    intro x
    dsimp [diagonalDensity]
    have h := abs_le.mp (hb x)
    constructor
    · positivity
    · nlinarith [mul_nonneg (show 0 ≤ 1/2+w x by linarith) (show 0 ≤ 1/2-w x by linarith)]
  simp only [oneDensity,integral_sub hd.integrableOn (hj.integrableOn.const_mul 2),integral_const_mul]
  rw [restricted_measure hB hU]
  ring


private theorem mean_two {B : Set ℝ} (hB : MeasurableSet B) (hU : B ⊆ domain)
    {w : ℝ → ℝ} (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1/2) :
    ∫ C, chooseCount B 2 C ∂law w =
      ∫ p, pairDensity w p ∂(volume.restrict B).prod (volume.restrict B) := by
  classical
  have hs (x : ℝ) : (member B x).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt ((member_le B x).trans_lt (by decide))
  have hpair (p : ℝ × ℝ) : (((member B p.1 + member B p.2).choose 2 : ℝ) * pairDensity w p) =
      (B ×ˢ B).indicator (pairDensity w) p := by
    by_cases hx : p.1 ∈ B <;> by_cases hy : p.2 ∈ B <;> simp [member,hx,hy,Set.indicator]
  rw [(samples hB hU hw hb 2).2]
  simp only [show Nat.choose 0 2 = 0 by decide,Nat.cast_zero,mul_zero,hs,zero_mul,integral_zero,add_zero,zero_add,
    hpair,integral_indicator (hB.prod hB),← Measure.prod_restrict,restricted_measure hB hU]

/-- The explicit zero-, one- and two-point Janossy law satisfies every determinantal
factorial moment equation on every measurable relatively compact test set. -/
theorem law_countMoments {w : ℝ → ℝ} (hw : Continuous w) (hb : ∀ x, |w x| ≤ 1/2) :
    CountMoments (law w) (kernel w) := by
  letI := probability_law hw hb
  intro B hB _ hdom n
  have hU : B ⊆ domain := subset_closure.trans hdom
  refine ⟨(samples hB hU hw hb n).1,?_⟩
  match n with
  | 0 => simp [chooseCount,zero_minor]
  | 1 => rw [mean_one hB hU hw hb,first_minor]
  | 2 => rw [mean_two hB hU hw hb,second_minor]
  | n+3 =>
    have h1 (x : ℝ) : (member B x).choose (n+3) = 0 :=
      Nat.choose_eq_zero_of_lt (by have := member_le B x; omega)
    have h2 (p : ℝ × ℝ) : (member B p.1 + member B p.2).choose (n+3) = 0 :=
      Nat.choose_eq_zero_of_lt (by have := member_le B p.1; have := member_le B p.2; omega)
    rw [(samples hB hU hw hb _).2]
    simp [minorMass,principal_large (show 2 < n+3 by omega),h1,h2]

/-- The two constructed determinantal processes have identical short
empty-window observations at every thinning and distinct long-window observations
at every positive retention probability. -/
theorem concrete_laws :
    IsProbabilityMeasure (law plus) ∧ IsProbabilityMeasure (law minus) ∧
    CountMoments (law plus) (kernel plus) ∧ CountMoments (law minus) (kernel minus) ∧
    law plus ≠ law minus ∧
    (∀ a t κ : ℝ, t ≤ 1/4 → Icc a (a+t) ⊆ domain → 0 ≤ κ → κ ≤ 1 →
      emptyAfterThinning (law plus) (Icc a (a+t)) κ = emptyAfterThinning (law minus) (Icc a (a+t)) κ) ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ 1 →
      emptyAfterThinning (law plus) window κ ≠ emptyAfterThinning (law minus) window κ := by
  have hp := law_countMoments smooth_plus.continuous (fun x => (feature_bounds x).1)
  have hm := law_countMoments smooth_minus.continuous (fun x => (feature_bounds x).2)
  exact ⟨probability_law smooth_plus.continuous (fun x => (feature_bounds x).1),
    probability_law smooth_minus.continuous (fun x => (feature_bounds x).2),
    hp,hm,distinct_laws hp hm,fun _ _ _ => short_probabilities hp hm,
    fun _ => long_probabilities hp hm⟩

end GapLaw.SmoothExample
