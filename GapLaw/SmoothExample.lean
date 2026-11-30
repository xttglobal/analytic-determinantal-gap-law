/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.Kernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ComplexConjugate ContDiff
namespace GapLaw.SmoothExample

/-- Two smooth bumps with disjoint, positively separated supports. -/
def bump (c : ℝ) : ContDiffBump c := ⟨1/16,1/8,by norm_num,by norm_num⟩

def f : ℝ → ℝ := bump (1/4)
def g : ℝ → ℝ := bump (3/4)
def plus (x : ℝ) := (f x + g x)/2
def minus (x : ℝ) := (f x - g x)/2

/-- Gram kernel of the two real features 1/2 and w/2. -/
def kernel (w : ℝ → ℝ) (z : ℝ × ℝ) : ℂ := ((1 + w z.1 * w z.2)/4 : ℝ)

theorem smooth_f : ContDiff ℝ ∞ f := (bump (1/4)).contDiff
theorem smooth_g : ContDiff ℝ ∞ g := (bump (3/4)).contDiff
theorem smooth_plus : ContDiff ℝ ∞ plus := (smooth_f.add smooth_g).div_const _
theorem smooth_minus : ContDiff ℝ ∞ minus := (smooth_f.sub smooth_g).div_const _

theorem smooth_kernel {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (kernel w) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.add ((hw.comp contDiff_fst).mul (hw.comp contDiff_snd))).div_const _)

private theorem near_center {c x : ℝ} (hx : bump c x ≠ 0) : |x-c| < 1/8 := by
  have hs : x ∈ Function.support (bump c) := hx
  simpa [ContDiffBump.support_eq,Metric.mem_ball,Real.dist_eq,bump] using hs

theorem separated {x y : ℝ} (hx : f x ≠ 0) (hy : g y ≠ 0) : 1/4 < |x-y| := by
  have h := abs_lt.mp (near_center hx)
  have k := abs_lt.mp (near_center hy)
  have hxy : x-y ≤ 0 := by linarith
  rw [abs_of_nonpos hxy]
  linarith

theorem fg_zero (x : ℝ) : f x * g x = 0 := by
  by_contra hz
  have h := separated (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)
  norm_num at h

theorem feature_bounds (x : ℝ) : |plus x| ≤ 1/2 ∧ |minus x| ≤ 1/2 := by
  have f₀ : 0 ≤ f x := (bump (1/4)).nonneg
  have f₁ : f x ≤ 1 := (bump (1/4)).le_one
  have g₀ : 0 ≤ g x := (bump (3/4)).nonneg
  have g₁ : g x ≤ 1 := (bump (3/4)).le_one
  rcases mul_eq_zero.mp (fg_zero x) with h | h <;>
    simp only [plus,minus,abs_le] <;> constructor <;> constructor <;> linarith

theorem kernel_positive {w : ℝ → ℝ} (hw : ∀ x, |w x| ≤ 1/2) (z : ℝ × ℝ) :
    0 < (kernel w z).re := by
  have hb : |w z.1 * w z.2| ≤ 1/2 * (1/2:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul (hw _) (hw _) (abs_nonneg _) (by norm_num)
  have hl := (abs_le.mp hb).1
  simp only [kernel, Complex.ofReal_re]
  linarith

theorem kernel_hermitian (w : ℝ → ℝ) (x y : ℝ) :
    kernel w (y,x) = conj (kernel w (x,y)) := by simp only [kernel, Complex.conj_ofReal, mul_comm]

theorem kernels_equal_near {x y : ℝ} (h : |x-y| ≤ 1/4) :
    kernel plus (x,y) = kernel minus (x,y) := by
  have fg (x y : ℝ) (h : |x-y| ≤ 1/4) : f x * g y = 0 := by
    by_contra hn
    exact (not_lt.mpr h) (separated (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn))
  have hxy := fg x y h
  have hyx := fg y x (by simpa [abs_sub_comm y x] using h)
  unfold kernel plus minus
  norm_cast
  dsimp
  nlinarith

/-- Pointwise agreement on any sufficiently short closed interval gives equality
of its full Fredholm series at every complex coupling. -/
theorem short_det (a t : ℝ) (ht : t ≤ 1/4) (κ : ℂ) :
    compactDet (kernel plus) (Icc a (a+t)) κ = compactDet (kernel minus) (Icc a (a+t)) κ := by
  have he : EqOn (kernel plus) (kernel minus) (Icc a (a+t) ×ˢ Icc a (a+t)) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact kernels_equal_near (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)
  apply tsum_congr
  intro n
  congr 1
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  intro x hx
  exact principal_congr he (fun i => hx i (mem_univ i))

theorem pair_minor (w : ℝ → ℝ) (x : Fin 2 → ℝ) :
    principal (kernel w) x = (((w (x 0) - w (x 1))^2 / 16 : ℝ) : ℂ) := by
  unfold principal
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply,kernel]
  push_cast
  ring

theorem pair_difference (x : Fin 2 → ℝ) :
    principal (kernel plus) x - principal (kernel minus) x =
      ((-(f (x 0)*g (x 1) + g (x 0)*f (x 1))/16 : ℝ) : ℂ) := by
  rw [pair_minor, pair_minor, ← Complex.ofReal_sub]
  congr 1
  dsimp [plus,minus]
  linear_combination (fg_zero (x 0))/16 + (fg_zero (x 1))/16

theorem principal_large {n : ℕ} (hn : 2 < n) (w : ℝ → ℝ) (x : Fin n → ℝ) :
    principal (kernel w) x = 0 := by
  let A : Matrix (Fin n) (Fin 2) ℂ := Matrix.of fun i => ![(1/2:ℂ),(w (x i):ℂ)/2]
  have he : Matrix.of (fun i j => kernel w (x i, x j)) = A * A.transpose := by
    ext i j
    simp [A,Matrix.mul_apply,Fin.sum_univ_two,kernel]
    ring
  unfold principal
  rw [he]
  by_contra hd
  have hr := (A * A.transpose).rank_of_isUnit
    (((Matrix.isUnit_iff_isUnit_det _).mpr) (isUnit_iff_ne_zero.mpr hd))
  have hb := (A.rank_mul_le_left A.transpose).trans A.rank_le_width
  rw [hr,Fintype.card_fin] at hb
  omega

/-- A compact window inside the ambient open interval that sees both bumps. -/
def window : Set ℝ := Icc (1/8) (7/8)

theorem window_interior : window ⊆ Ioo (0:ℝ) 1 := by
  intro x hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

private theorem bump_mass_pos {c : ℝ} (hc : c = 1/4 ∨ c = 3/4) :
    0 < ∫ x in window, bump c x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (bump c).integral_pos
  · intro x hx
    by_contra hn
    have h := abs_lt.mp (near_center hn)
    apply hx
    rcases hc with rfl | rfl <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem masses_positive : 0 < ∫ x in window, f x ∧ 0 < ∫ x in window, g x :=
  ⟨bump_mass_pos (Or.inl rfl),bump_mass_pos (Or.inr rfl)⟩

private theorem cross_integral {B : Set ℝ} (p q : ℝ → ℝ) :
    (∫ x : Fin 2 → ℝ in univ.pi (fun _ => B), p (x 0) * q (x 1)) =
      (∫ x in B, p x) * ∫ x in B, q x := by
  rw [volume_pi,Measure.restrict_pi_pi]
  have h := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 2 => (volume : Measure ℝ).restrict B) (![p,q] : Fin 2 → ℝ → ℝ)
  simpa [Fin.prod_univ_two] using h

private theorem cross_integrable {B : Set ℝ} {p q : ℝ → ℝ}
    (hp : IntegrableOn p B) (hq : IntegrableOn q B) :
    IntegrableOn (fun x : Fin 2 → ℝ => p (x 0) * q (x 1)) (univ.pi (fun _ => B)) := by
  unfold IntegrableOn
  rw [volume_pi,Measure.restrict_pi_pi]
  have hh : ∀ i : Fin 2, Integrable ((![p,q] : Fin 2 → ℝ → ℝ) i) (volume.restrict B) := by
    intro i
    fin_cases i <;> assumption
  simpa [Fin.prod_univ_two] using Integrable.fintype_prod hh

/-- The difference of the integrated second factorial moments. -/
theorem mass_difference {B : Set ℝ} (hc : IsCompact B) :
    minorMass (kernel plus) B 2 - minorMass (kernel minus) B 2 =
      ((-(∫ x in B, f x)*(∫ x in B, g x)/16 : ℝ) : ℂ) := by
  let T : Set (Fin 2 → ℝ) := univ.pi (fun _ => B)
  have hT : IsCompact T := isCompact_univ_pi fun _ => hc
  have hi (w : ℝ → ℝ) (hw : Continuous w) :
      IntegrableOn (fun x : Fin 2 → ℝ => principal (kernel w) x) T := by
    simp_rw [pair_minor]
    exact (by fun_prop : Continuous (fun x : Fin 2 → ℝ =>
      (((w (x 0) - w (x 1))^2/16 : ℝ):ℂ))).continuousOn.integrableOn_compact hT
  have hf : IntegrableOn f B := smooth_f.continuous.continuousOn.integrableOn_compact hc
  have hg : IntegrableOn g B := smooth_g.continuous.continuousOn.integrableOn_compact hc
  unfold minorMass
  rw [← mul_sub, ← integral_sub (hi plus smooth_plus.continuous) (hi minus smooth_minus.continuous)]
  simp_rw [pair_difference]
  rw [integral_complex_ofReal,integral_div,integral_neg,integral_add (cross_integrable hf hg)
    (cross_integrable hg hf),cross_integral,cross_integral]
  norm_num [Nat.factorial]
  ring

theorem det_difference (κ : ℂ) :
    compactDet (kernel plus) window κ - compactDet (kernel minus) window κ =
      -κ^2 * ((∫ x in window, f x : ℝ):ℂ) * ((∫ x in window, g x : ℝ):ℂ) / 16 := by
  have hsum (w : ℝ → ℝ) : compactDet (kernel w) window κ =
      ∑ n ∈ Finset.range 3, (-κ)^n * minorMass (kernel w) window n := by
    rw [compactDet_series]
    apply tsum_eq_sum
    intro n hn
    have hh : 2 < n := by simp only [Finset.mem_range,not_lt] at hn; omega
    simp [minorMass,principal_large hh]
  have hzero : minorMass (kernel plus) window 0 = minorMass (kernel minus) window 0 := by
    simp [minorMass,principal]
  have hone : minorMass (kernel plus) window 1 = minorMass (kernel minus) window 1 := by
    unfold minorMass
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simpa only [principal,Matrix.det_unique,Matrix.of_apply] using
      (kernels_equal_near (x := x default) (y := x default) (by simp))
  rw [hsum,hsum,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,hzero,hone]
  have hd := mass_difference (B := window) isCompact_Icc
  push_cast at hd
  linear_combination κ^2 * hd

theorem long_det_ne {κ : ℂ} (hκ : κ ≠ 0) :
    compactDet (kernel plus) window κ ≠ compactDet (kernel minus) window κ := by
  apply sub_ne_zero.mp
  rw [det_difference]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hκ))
    (Complex.ofReal_ne_zero.mpr masses_positive.1.ne'))
    (Complex.ofReal_ne_zero.mpr masses_positive.2.ne')) (by norm_num)

theorem distinct_laws {μ ν : Measure (Configuration (Ioo (0:ℝ) 1))}
    (hμ : CountMoments μ (kernel plus)) (hν : CountMoments ν (kernel minus)) : μ ≠ ν := by
  intro he
  subst ν
  have hp := (hμ window measurableSet_Icc (by simpa [window] using
    (isCompact_Icc : IsCompact window)) (by simpa [window] using window_interior) 2).2
  have hm := (hν window measurableSet_Icc (by simpa [window] using
    (isCompact_Icc : IsCompact window)) (by simpa [window] using window_interior) 2).2
  have hh := mass_difference (B := window) isCompact_Icc
  rw [← hp,← hm,sub_self] at hh
  have hreal := congrArg Complex.re hh
  simp only [Complex.zero_re,Complex.ofReal_re] at hreal
  nlinarith [mul_pos masses_positive.1 masses_positive.2]

theorem summable_masses (w : ℝ → ℝ) (B : Set ℝ) : Summable (minorMass (kernel w) B) := by
  apply HasSum.summable (a := ∑ n ∈ Finset.range 3, minorMass (kernel w) B n)
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hh : 2 < n := by simp only [Finset.mem_range,not_lt] at hn; omega
  simp [minorMass,principal_large hh]

theorem short_probabilities {μ ν : Measure (Configuration (Ioo (0:ℝ) 1))}
    (hμ : CountMoments μ (kernel plus)) (hν : CountMoments ν (kernel minus))
    {a t κ : ℝ} (ht : t ≤ 1/4) (hU : Icc a (a+t) ⊆ Ioo 0 1) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    emptyAfterThinning μ (Icc a (a+t)) κ = emptyAfterThinning ν (Icc a (a+t)) κ := by
  apply Complex.ofReal_injective
  have hsub : closure (Icc a (a+t)) ⊆ Ioo 0 1 := by simpa using hU
  rw [thinning_of_moments hμ measurableSet_Icc (by simpa using (isCompact_Icc : IsCompact (Icc a (a+t)))) hsub (summable_masses _ _) h0 h1,
    thinning_of_moments hν measurableSet_Icc (by simpa using (isCompact_Icc : IsCompact (Icc a (a+t)))) hsub (summable_masses _ _) h0 h1]
  exact short_det a t ht κ

theorem long_probabilities {μ ν : Measure (Configuration (Ioo (0:ℝ) 1))}
    (hμ : CountMoments μ (kernel plus)) (hν : CountMoments ν (kernel minus))
    {κ : ℝ} (h0 : 0 < κ) (h1 : κ ≤ 1) :
    emptyAfterThinning μ window κ ≠ emptyAfterThinning ν window κ := by
  intro he
  apply long_det_ne (κ := (κ : ℂ)) (Complex.ofReal_ne_zero.mpr h0.ne')
  have hsub : closure window ⊆ Ioo 0 1 := by simpa [window] using window_interior
  have hc : IsCompact (closure window) := (isCompact_Icc : IsCompact window).closure
  rw [← thinning_of_moments (B := window) hμ measurableSet_Icc hc hsub (summable_masses _ _) h0.le h1,
    ← thinning_of_moments (B := window) hν measurableSet_Icc hc hsub (summable_masses _ _) h0.le h1,he]

end GapLaw.SmoothExample
