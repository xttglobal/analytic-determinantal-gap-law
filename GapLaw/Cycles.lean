/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.Kernel
import Mathlib.Logic.Equiv.Fin.Rotate

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GapLaw

def unitCube (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => Icc 0 1)

theorem volume_unitCube (n : ℕ) : volume (unitCube n) = 1 := by
  unfold unitCube
  rw [volume_pi_pi]
  simp [Real.volume_Icc]

theorem compact_unitCube (n : ℕ) : IsCompact (unitCube n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

def cycleProduct (K : Kernel) (a t : ℝ) {n : ℕ} (x : Fin (n+1) → ℝ) : ℂ :=
  ∏ i, K (a+t*x i, a+t*x (finRotate _ i))

theorem cycleTerm_eq (K : Kernel) (a t : ℝ) (κ : ℂ) (n : ℕ) :
    cycleTerm K a t κ n = -(κ*(t:ℂ))^(n+1)/(n+1:ℂ) *
      ∫ z in unitCube (n+1), cycleProduct K a t z := by
  simp only [cycleTerm,cycleProduct,Fin.snoc_eq_cons_rotate,Fin.cons_self_tail,unitCube]

/-- Every neighborhood of a diagonal point contains the images of all the unit
squares for sufficiently small signed lengths. -/
theorem affine_squares_small {a : ℝ} {s : Set (ℝ × ℝ)} (hs : s ∈ 𝓝 (a,a)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, (a+t*x,a+t*y) ∈ s := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  intro x hx y hy
  apply hb
  have h (w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) : dist (a+t*w) a < r := by
    rw [Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg hw.1]
    exact (mul_le_of_le_one_right (abs_nonneg t) hw.2).trans_lt (by simpa [mem_ball,Real.dist_eq] using ht)
  exact max_lt (h _ hx) (h _ hy)

theorem geometric_cycle_bound (K : Kernel) {a : ℝ} (hK : ContinuousAt K (a,a)) (κ : ℂ) :
    ∃ M > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∀ n : ℕ,
      ‖cycleTerm K a t κ n‖ ≤ (M * |t|)^(n+1) := by
  let C := ‖K (a,a)‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : ∀ᶠ w in 𝓝 (a,a), ‖K w‖ < C :=
    hK.norm.eventually_lt continuousAt_const (by dsimp [C]; linarith)
  refine ⟨(‖κ‖+1)*C,by positivity,?_⟩
  filter_upwards [affine_squares_small hb] with t ht
  intro n
  have hint : ‖∫ z in unitCube (n+1), cycleProduct K a t z‖ ≤ C^(n+1) := by
    have bound (z : Fin (n+1) → ℝ) (hz : z ∈ unitCube (n+1)) : ‖cycleProduct K a t z‖ ≤ C^(n+1) := by
      rw [cycleProduct,norm_prod]
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        Finset.prod_le_prod (s := Finset.univ) (fun _ _ => norm_nonneg _)
          (fun i _ => (ht (z i) (hz i (mem_univ _)) _ (hz (finRotate _ i) (mem_univ _))).le)
    have hμ := volume_unitCube (n+1)
    simpa [measureReal_def,hμ] using norm_setIntegral_le_of_norm_le_const
      (μ := volume) (s := unitCube (n+1)) (by simp [hμ]) bound
  rw [cycleTerm_eq,norm_mul,norm_div,norm_neg,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    exact_mod_cast (Complex.norm_natCast (n+1))
  rw [hn]
  calc
    _ ≤ (‖κ‖ * |t|) ^ (n+1) * C^(n+1) := mul_le_mul
      (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])) hint (norm_nonneg _) (by positivity)
    _ = (‖κ‖*C*|t|)^(n+1) := by rw [← mul_pow]; ring
    _ ≤ _ := by gcongr; linarith

/-- Equality of raw determinants gives equality of the real parts of the
normalized cycle sums, without making any choice of a complex logarithm. -/
theorem ShortData.real_cycle_eq {U : Set ℝ} {K L : Kernel} {κ : ℝ}
    (he : ShortData U K L κ) (hU : IsOpen U) (hK : AnalyticOnNhd ℝ K (U ×ˢ U))
    (hL : AnalyticOnNhd ℝ L (U ×ˢ U)) {a : ℝ} (ha : a ∈ U) :
    ∀ᶠ t in 𝓝[Ioi 0] (0:ℝ),
      (∑' n, (cycleTerm K a t κ n).re) = ∑' n, (cycleTerm L a t κ n).re := by
  obtain ⟨r,hr,hd⟩ := he a ha
  filter_upwards [short_cycle_series hU hK ha κ, short_cycle_series hU hL ha κ,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t hk hl ht htr
  have h := congrArg norm (hk.2.trans ((hd t ht htr).2.trans hl.2.symm))
  simp only [Complex.norm_exp,Real.exp_eq_exp] at h
  simpa only [Complex.re_tsum hk.1.of_norm,Complex.re_tsum hl.1.of_norm] using h

end GapLaw

namespace GapLaw

/-- The normalized real logarithm is determined through any specified
transverse degree by finitely many integrated cycles. -/
theorem finite_cycle_remainder {U : Set ℝ} {K : Kernel} (hU : IsOpen U)
    (hK : AnalyticOnNhd ℝ K (U ×ˢ U)) {a : ℝ} (ha : a ∈ U) (κ : ℝ) (d : ℕ) :
    Tendsto (fun t : ℝ =>
      ((∑ n ∈ Finset.range d, (cycleTerm K a t κ n).re) -
        (∑' n, (cycleTerm K a t κ n).re)) / t^d) (𝓝[Ioi 0] 0) (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := geometric_cycle_bound K (hK (a,a) ⟨ha,ha⟩).continuousAt κ
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[Ioi 0] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : Tendsto (fun t : ℝ => M*t) (𝓝[Ioi 0] 0) (𝓝 0) := by
    simpa using ht0.const_mul M
  have hmajor : Tendsto (fun t : ℝ => M*t * M^d / (1-M*t)) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => M*t * M^d / (1-M*t)) (𝓝[Ioi 0] 0) (𝓝 (0*M^d/(1-0))) :=
      (hz.mul_const (M^d)).div (tendsto_const_nhds.sub hz) (by norm_num)
    simpa only [zero_mul,zero_div] using hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hmajor
  filter_upwards [mem_nhdsWithin_of_mem_nhds hbound,short_cycle_series hU hK ha κ,
    self_mem_nhdsWithin,hz.eventually (Iio_mem_nhds zero_lt_one)] with t hb hS ht hlt
  have ht' : 0 < t := ht
  have hlt' : M*t < 1 := hlt
  have hb' (n : ℕ) : ‖(cycleTerm K a t κ n).re‖ ≤ (M*t)*(M*t)^n :=
    (Complex.abs_re_le_norm _).trans (by simpa [abs_of_pos ht',pow_succ,mul_comm] using hb n)
  have h := norm_sub_le_of_geometric_bound_of_hasSum hlt' hb'
    (Complex.hasSum_re hS.1.of_norm.hasSum) d
  rw [Complex.re_tsum hS.1.of_norm] at h
  rw [norm_div,norm_pow,Real.norm_of_nonneg ht'.le]
  calc
    _ ≤ ((M*t)*(M*t)^d/(1-M*t))/t^d := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_pow]; field_simp

/-- A single-coupling equality forces every finite-order scaled difference of
cycle sums through that order to tend to zero. This statement includes the
entire infinite Fredholm tail. -/
theorem ShortData.finite_cycle_eq {U : Set ℝ} {K L : Kernel} {κ : ℝ}
    (he : ShortData U K L κ) (hU : IsOpen U) (hK : AnalyticOnNhd ℝ K (U ×ˢ U))
    (hL : AnalyticOnNhd ℝ L (U ×ˢ U)) {a : ℝ} (ha : a ∈ U) (d : ℕ) :
    Tendsto (fun t : ℝ => (∑ n ∈ Finset.range d,
      ((cycleTerm K a t κ n).re - (cycleTerm L a t κ n).re)) / t^d)
      (𝓝[Ioi 0] 0) (𝓝 0) := by
  have h := (finite_cycle_remainder hU hK ha κ d).sub (finite_cycle_remainder hU hL ha κ d)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [he.real_cycle_eq hU hK hL ha] with t ht
  rw [Finset.sum_sub_distrib,ht]
  ring

end GapLaw
