/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic

/-! Mixed triangle positivity.
The integral is the Lebesgue integral on the closed unit cube. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace GapLaw.IntegralKernel.Triangle

def phase (r : ℕ) (u v w : ℝ) : ℝ :=
  (u-v)^r + (v-w)^r + (w-u)^r

def cube : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
def integrand (r s : ℕ) (p : ℝ × ℝ × ℝ) : ℝ :=
  phase r p.1 p.2.1 p.2.2 * phase s p.1 p.2.1 p.2.2

def mixedIntegral (r s : ℕ) : ℝ := ∫ p in cube, integrand r s p

lemma strict_superadditive {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (hn : 2 ≤ n) : a^n + b^n < (a+b)^n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpow := pow_add_pow_le ha.le hb.le (by omega : 2+k-1 ≠ 0)
  have hx : 0 < a * b^(2+k-1) + b * a^(2+k-1) := by positivity
  have he : 2+k = (2+k-1)+1 := by omega
  rw [he, pow_succ', pow_succ', pow_succ']
  calc
    a * a^(2+k-1) + b * b^(2+k-1) <
        (a+b) * (a^(2+k-1)+b^(2+k-1)) := by nlinarith
    _ ≤ (a+b) * (a+b)^(2+k-1) := mul_le_mul_of_nonneg_left hpow (by positivity)

lemma phase_swap (r : ℕ) (hr : Odd r) (u v w : ℝ) :
    phase r v u w = -phase r u v w := by
  have huv : (v-u)^r = -(u-v)^r := by rw [← neg_sub, hr.neg_pow]
  have hvw : (w-v)^r = -(v-w)^r := by rw [← neg_sub, hr.neg_pow]
  have huw : (u-w)^r = -(w-u)^r := by rw [← neg_sub, hr.neg_pow]
  simp only [phase, huv, hvw, huw]
  ring

lemma phase_rotate (r : ℕ) (u v w : ℝ) :
    phase r v w u = phase r u v w := by unfold phase; ring

lemma phase_pos_ordered (r : ℕ) (hr : Odd r) (hn : 3 ≤ r)
    {u v w : ℝ} (huv : u < v) (hvw : v < w) : 0 < phase r u v w := by
  have h := strict_superadditive (sub_pos.mpr huv) (sub_pos.mpr hvw) (by omega : 2 ≤ r)
  have huv' : (u-v)^r = -(v-u)^r := by rw [← neg_sub, hr.neg_pow]
  have hvw' : (v-w)^r = -(w-v)^r := by rw [← neg_sub, hr.neg_pow]
  rw [phase, huv', hvw']
  have he : v-u+(w-v) = w-u := by ring
  rw [he] at h
  linarith

lemma phase_nonneg_ordered (r : ℕ) (hr : Odd r) (hn : 3 ≤ r)
    {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) : 0 ≤ phase r u v w := by
  rcases huv.eq_or_lt with he | he
  · subst v
    have h : (u-w)^r = -(w-u)^r := by rw [← neg_sub, hr.neg_pow]
    simp [phase, h, show r ≠ 0 by omega]
  · rcases hvw.eq_or_lt with hf | hf
    · subst w
      have h : (u-v)^r = -(v-u)^r := by rw [← neg_sub, hr.neg_pow]
      simp [phase, h, show r ≠ 0 by omega]
    · exact (phase_pos_ordered r hr hn he hf).le

/-- Arbitrary odd orders have compatible signs in every ordering region. -/
theorem mixed_nonneg (r s : ℕ) (hr : Odd r) (hs : Odd s)
    (hrr : 3 ≤ r) (hss : 3 ≤ s) (u v w : ℝ) :
    0 ≤ phase r u v w * phase s u v w := by
  have ordered (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
      0 ≤ phase r a b c * phase s a b c :=
    mul_nonneg (phase_nonneg_ordered r hr hrr hab hbc)
      (phase_nonneg_ordered s hs hss hab hbc)
  rcases le_total u v with huv | hvu
  · rcases le_total v w with hvw | hwv
    · exact ordered u v w huv hvw
    · rcases le_total u w with huw | hwu
      · have h := ordered u w v huw hwv
        rw [phase_rotate r v u w, phase_rotate s v u w,
          phase_swap r hr u v w, phase_swap s hs u v w, neg_mul_neg] at h
        exact h
      · simpa only [phase_rotate r w u v, phase_rotate s w u v,
          phase_rotate r u v w, phase_rotate s u v w] using ordered w u v hwu huv
  · rcases le_total u w with huw | hwu
    · have h := ordered v u w hvu huw
      simpa only [phase_swap r hr u v w, phase_swap s hs u v w, neg_mul_neg] using h
    · rcases le_total v w with hvw | hwv
      · simpa only [phase_rotate r u v w, phase_rotate s u v w] using ordered v w u hvw hwu
      · have h := ordered w v u hwv hvu
        rw [← phase_rotate r w v u, ← phase_rotate s w v u,
          phase_swap r hr u v w, phase_swap s hs u v w, neg_mul_neg] at h
        exact h

lemma continuous_integrand (r s : ℕ) : Continuous (integrand r s) := by
  unfold integrand phase
  fun_prop

/-- Positivity of the mixed triangle integral on [0,1]^3 for all odd r, s ≥ 3. -/
theorem mixedIntegral_pos (r s : ℕ) (hr : Odd r) (hs : Odd s)
    (hrr : 3 ≤ r) (hss : 3 ≤ s) : 0 < mixedIntegral r s := by
  have hc := continuous_integrand r s
  have hcompact : IsCompact cube := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hint : IntegrableOn (integrand r s) cube := hc.continuousOn.integrableOn_compact hcompact
  have hn : 0 ≤ integrand r s := fun p => mixed_nonneg r s hr hs hrr hss _ _ _
  rw [mixedIntegral, integral_pos_iff_support_of_nonneg hn hint]
  let O : Set (ℝ × ℝ × ℝ) :=
    (Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1)) ∩ {p | 0 < integrand r s p}
  have ho : IsOpen O :=
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).inter (isOpen_lt continuous_const hc)
  have hp : ((1/4, 1/2, 3/4) : ℝ × ℝ × ℝ) ∈ O := by
    constructor
    · norm_num
    · exact mul_pos (phase_pos_ordered r hr hrr (by norm_num) (by norm_num))
        (phase_pos_ordered s hs hss (by norm_num) (by norm_num))
  have hmeasure : 0 < volume O := ho.measure_pos volume ⟨_, hp⟩
  have hsub : O ⊆ Function.support (integrand r s) ∩ cube := by
    rintro p ⟨⟨ha, hb, hd⟩, hp⟩
    exact ⟨ne_of_gt hp, ⟨⟨ha.1.le, ha.2.le⟩, ⟨hb.1.le, hb.2.le⟩, ⟨hd.1.le, hd.2.le⟩⟩⟩
  rw [Measure.restrict_apply hc.isOpen_support.measurableSet]
  exact hmeasure.trans_le (measure_mono hsub)

end GapLaw.IntegralKernel.Triangle
