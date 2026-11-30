/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.AnalyticSeparation
import GapLaw.IntegralKernel.L2Series
import Mathlib.Analysis.Analytic.Basic
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BigOperators ComplexConjugate InnerProductSpace
namespace GapLaw.IntegralKernel.PolynomialFeatures
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def scale (μ : Measure ℝ) [IsFiniteMeasure μ] : ℝ :=
  (measureUnivNNReal μ : ℝ)^((2 : ENNReal).toReal)⁻¹

lemma scale_nonneg : 0≤scale μ := Real.rpow_nonneg (NNReal.coe_nonneg _) _

def monomial (S : Set ℝ) (a : ℝ) (m : ℕ) : ℝ → ℂ :=
  S.indicator (fun x => ((x-a:ℝ):ℂ)^m)

omit [IsFiniteMeasure μ] in
lemma monomial_measurable (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) (m : ℕ) :
    AEStronglyMeasurable (monomial S a m) μ := by
  have hc : Continuous (fun x : ℝ => ((x-a:ℝ):ℂ)^m) :=
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).pow m
  exact hc.aestronglyMeasurable.indicator hS

lemma monomial_bound (S : Set ℝ) (a : ℝ) (r : NNReal)
    (hS : S⊆Set.Icc (a-r) (a+r)) (m : ℕ) (x : ℝ) :
    ‖monomial S a m x‖≤(r:ℝ)^m := by
  by_cases hx : x∈S
  · have hxs := hS hx
    have hb : |x-a|≤(r:ℝ) := abs_le.mpr ⟨by linarith [hxs.1],by linarith [hxs.2]⟩
    simp only [monomial,Set.indicator_of_mem hx,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb m
  · simp only [monomial,Set.indicator_of_notMem hx,norm_zero]
    exact pow_nonneg r.coe_nonneg m

lemma monomial_memLp (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) (r : NNReal)
    (hB : S⊆Set.Icc (a-r) (a+r)) (m : ℕ) : MemLp (monomial S a m) 2 μ :=
  MemLp.of_bound (monomial_measurable S hS a m) ((r:ℝ)^m)
    (Eventually.of_forall (monomial_bound S a r hB m))

def feature (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) (r : NNReal)
    (hB : S⊆Set.Icc (a-r) (a+r)) (m : ℕ) : Lp ℂ 2 μ :=
  (monomial_memLp S hS a r hB m).toLp (monomial S a m)

lemma feature_ae (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) (r : NNReal)
    (hB : S⊆Set.Icc (a-r) (a+r)) (m : ℕ) :
    ∀ᵐ x ∂μ, feature (μ := μ) S hS a r hB m x=monomial S a m x := MemLp.coeFn_toLp _

lemma feature_norm (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) (r : NNReal)
    (hB : S⊆Set.Icc (a-r) (a+r)) (m : ℕ) :
    ‖feature (μ := μ) S hS a r hB m‖≤scale μ*(r:ℝ)^m := by
  apply Lp.norm_le_of_ae_bound (pow_nonneg r.coe_nonneg m)
  filter_upwards [feature_ae (μ := μ) S hS a r hB m] with x hx
  rw [hx]
  exact monomial_bound S a r hB m x

def Index := Σ n : ℕ, Finset (Fin n)
instance : Countable Index := inferInstanceAs (Countable (Σ n : ℕ, Finset (Fin n)))

def left (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) (r : NNReal)
    (hB : S⊆Set.Icc (a-r) (a+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (i : Index) : Lp ℂ 2 μ :=
  AnalyticSeparation.coefficient (p i.1) i.2 • feature S hS a r hB i.2.card

def right (T : Set ℝ) (hT : MeasurableSet T) (b : ℝ) (r : NNReal)
    (hB : T⊆Set.Icc (b-r) (b+r)) (i : Index) : Lp ℂ 2 μ :=
  feature T hT b r hB (i.1-i.2.card)

lemma index_card (i : Index) : i.2.card ≤ i.1 := by
  simpa using i.2.card_le_univ

lemma feature_mass (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (a b : ℝ) (r : NNReal) (hBS : S⊆Set.Icc (a-r) (a+r))
    (hBT : T⊆Set.Icc (b-r) (b+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (i : Index) :
    ‖left (μ:=μ) S hS a r hBS p i‖*‖right (μ:=μ) T hT b r hBT i‖≤
      (scale μ)^2*(‖AnalyticSeparation.coefficient (p i.1) i.2‖*(r:ℝ)^i.1) := by
  rw [left,right,norm_smul]
  calc
    _ ≤ (‖AnalyticSeparation.coefficient (p i.1) i.2‖*
        (scale μ*(r:ℝ)^i.2.card))*(scale μ*(r:ℝ)^(i.1-i.2.card)) := by
      gcongr
      · exact mul_nonneg (norm_nonneg _) (mul_nonneg (scale_nonneg (μ:=μ)) (pow_nonneg r.coe_nonneg _))
      · exact feature_norm (μ:=μ) S hS a r hBS i.2.card
      · exact feature_norm (μ:=μ) T hT b r hBT (i.1-i.2.card)
    _ = (scale μ)^2*(‖AnalyticSeparation.coefficient (p i.1) i.2‖*
        ((r:ℝ)^i.2.card*(r:ℝ)^(i.1-i.2.card))) := by ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le (index_card i)]

lemma coefficient_mass_summable (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (r : NNReal) (hr : ((2*r : NNReal) : ENNReal)<p.radius) :
    Summable (fun i : Index => ‖AnalyticSeparation.coefficient (p i.1) i.2‖*(r:ℝ)^i.1) := by
  apply (summable_sigma_of_nonneg (fun i =>
    mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))).mpr
  constructor
  · intro n
    exact Summable.of_finite
  · simpa only [tsum_fintype] using AnalyticSeparation.separated_summable p r hr

theorem feature_mass_summable (S T : Set ℝ) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (a b : ℝ) (r : NNReal)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (hr : ((2*r : NNReal) : ENNReal)<p.radius) :
    Summable (fun i : Index => ‖left (μ:=μ) S hS a r hBS p i‖*
      ‖right (μ:=μ) T hT b r hBT i‖) := by
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (feature_mass S T hS hT a b r hBS hBT p)
    ((coefficient_mass_summable p r hr).mul_left ((scale μ)^2))

def term (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (i : Index) (x y : ℝ) : ℂ :=
  AnalyticSeparation.coefficient (p i.1) i.2 * (x:ℂ)^i.2.card * (y:ℂ)^(i.1-i.2.card)

lemma term_bound (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (r : NNReal)
    (x y : ℝ) (hx : |x|≤r) (hy : |y|≤r) (i : Index) :
    ‖term p i x y‖≤‖AnalyticSeparation.coefficient (p i.1) i.2‖*(r:ℝ)^i.1 := by
  simp only [term,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (‖AnalyticSeparation.coefficient (p i.1) i.2‖*(r:ℝ)^i.2.card)*
      (r:ℝ)^(i.1-i.2.card) := by gcongr
    _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le (index_card i)]

lemma term_summable (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<p.radius)
    (x y : ℝ) (hx : |x|≤r) (hy : |y|≤r) :
    Summable (fun i : Index => term p i x y) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (term_bound p r x y hx hy) (coefficient_mass_summable p r hr)

lemma degree_sum (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (n : ℕ) (x y : ℝ) :
    (∑ s : Finset (Fin n), term p ⟨n,s⟩ x y)=p n (fun _ => (x,y)) := by
  rw [AnalyticSeparation.expansion]
  apply Finset.sum_congr rfl
  intro s _
  simp only [term,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

/-- Absolute separated Taylor summation reconstructs the analytic function. -/
theorem series_eq (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (x y : ℝ) (hx : |x|≤r) (hy : |y|≤r) :
    (∑' i : Index, term p i x y)=f (a+x,b+y) := by
  have hrad := lt_of_lt_of_le hr hp.r_le
  have hsmall : (r : ENNReal)<R := lt_of_le_of_lt (by
    exact_mod_cast (show r≤2*r by nlinarith [r.coe_nonneg])) hr
  have hnorm : ‖(x,y)‖≤(r:ℝ) := by
    simpa only [Prod.norm_def,Real.norm_eq_abs] using max_le hx hy
  have hball : (x,y)∈Metric.eball (0 : ℝ × ℝ) R := by
    rw [Metric.mem_eball,edist_dist,dist_zero_right]
    apply lt_of_le_of_lt _ hsmall
    rw [←ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hs := hp.hasSum hball
  calc
    _ = ∑' n : ℕ, ∑' s : Finset (Fin n), term p ⟨n,s⟩ x y :=
      Summable.tsum_sigma' (fun _ => Summable.of_finite)
        (term_summable p r hrad x y hx hy)
    _ = ∑' n : ℕ, p n (fun _ => (x,y)) := by
      apply tsum_congr
      intro n
      rw [tsum_fintype,degree_sum]
    _ = _ := hs.tsum_eq

lemma monomial_conj (S : Set ℝ) (a : ℝ) (m : ℕ) (x : ℝ) :
    conj (monomial S a m x)=monomial S a m x := by
  by_cases hx : x∈S <;> simp [monomial,hx]

def rectangle (f : ℝ × ℝ → ℂ) (S T : Set ℝ) (x y : ℝ) : ℂ :=
  S.indicator (fun x => T.indicator (fun y => f (x,y)) y) x

lemma cut_series_eq (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (S T : Set ℝ) (hBS : S⊆Set.Icc (a-r) (a+r))
    (hBT : T⊆Set.Icc (b-r) (b+r)) (x y : ℝ) :
    (∑' i : Index, AnalyticSeparation.coefficient (p i.1) i.2 *
      monomial S a i.2.card x * monomial T b (i.1-i.2.card) y)=
      rectangle f S T x y := by
  by_cases hx : x∈S
  · by_cases hy : y∈T
    · have hxx : |x-a|≤(r:ℝ) := abs_le.mpr
        ⟨by linarith [(hBS hx).1],by linarith [(hBS hx).2]⟩
      have hyy : |y-b|≤(r:ℝ) := abs_le.mpr
        ⟨by linarith [(hBT hy).1],by linarith [(hBT hy).2]⟩
      simp only [monomial,Set.indicator_of_mem hx,Set.indicator_of_mem hy,
        rectangle]
      have he := series_eq f p a b R hp r hr (x-a) (y-b) hxx hyy
      simpa only [term,add_sub_cancel] using he
    · simp [monomial,rectangle,hy]
  · simp [monomial,rectangle,hx]

lemma left_ae (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) (r : NNReal)
    (hBS : S⊆Set.Icc (a-r) (a+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (i : Index) :
    ∀ᵐ x ∂μ, left (μ:=μ) S hS a r hBS p i x=
      AnalyticSeparation.coefficient (p i.1) i.2 * monomial S a i.2.card x := by
  filter_upwards [Lp.coeFn_smul (AnalyticSeparation.coefficient (p i.1) i.2)
      (feature (μ:=μ) S hS a r hBS i.2.card),
    feature_ae (μ:=μ) S hS a r hBS i.2.card] with x hx hf
  simpa only [left,Pi.smul_apply,smul_eq_mul,hf] using hx

/-- A single full-measure set reconstructs both the off-diagonal kernel and its
diagonal. This avoids restricting a product-ae equality to a null diagonal. -/
theorem kernel_on_common_set (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r)) :
    ∃ E : Set ℝ, (∀ᵐ x ∂μ, x∈E) ∧ ∀ x∈E, ∀ y∈E,
      L2Series.kernel (left (μ:=μ) S hS a r hBS p)
        (right (μ:=μ) T hT b r hBT) x y=rectangle f S T x y := by
  let E : Set ℝ := {x | (∀ i : Index, left (μ:=μ) S hS a r hBS p i x=
    AnalyticSeparation.coefficient (p i.1) i.2 * monomial S a i.2.card x) ∧
    ∀ i : Index, right (μ:=μ) T hT b r hBT i x=monomial T b (i.1-i.2.card) x}
  have hE : ∀ᵐ x ∂μ, x∈E := by
    filter_upwards [ae_all_iff.mpr (left_ae (μ:=μ) S hS a r hBS p),
      ae_all_iff.mpr (fun i : Index => feature_ae (μ:=μ) T hT b r hBT (i.1-i.2.card))]
      with x hx hy
    exact ⟨hx,hy⟩
  refine ⟨E,hE,?_⟩
  intro x hx y hy
  unfold L2Series.kernel
  have he : ∀ i : Index,
      left (μ:=μ) S hS a r hBS p i x * conj (right (μ:=μ) T hT b r hBT i y)=
        AnalyticSeparation.coefficient (p i.1) i.2 * monomial S a i.2.card x *
          monomial T b (i.1-i.2.card) y := by
    intro i
    rw [hx.1 i,hy.2 i,monomial_conj]
  rw [tsum_congr he]
  exact cut_series_eq f p a b R hp r hr S T hBS hBT x y

def cutTerm (S T : Set ℝ) (a b : ℝ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (i : Index) (z : ℝ × ℝ) : ℂ :=
  AnalyticSeparation.coefficient (p i.1) i.2 * monomial S a i.2.card z.1 *
    monomial T b (i.1-i.2.card) z.2

lemma cutTerm_bound (S T : Set ℝ) (a b : ℝ) (r : NNReal)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (i : Index) (z : ℝ × ℝ) :
    ‖cutTerm S T a b p i z‖≤‖AnalyticSeparation.coefficient (p i.1) i.2‖*(r:ℝ)^i.1 := by
  simp only [cutTerm,norm_mul]
  calc
    _ ≤ (‖AnalyticSeparation.coefficient (p i.1) i.2‖*(r:ℝ)^i.2.card)*
        (r:ℝ)^(i.1-i.2.card) := by
      gcongr
      · exact monomial_bound S a r hBS i.2.card z.1
      · exact monomial_bound T b r hBT (i.1-i.2.card) z.2
    _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le (index_card i)]

/-- The polynomial kernel truncations converge uniformly everywhere,
including across the measurable cutoff boundaries. -/
theorem kernel_uniform (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (S T : Set ℝ) (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r)) :
    TendstoUniformly
      (fun J : Finset Index => fun z => ∑ i∈J, cutTerm S T a b p i z)
      (fun z => rectangle f S T z.1 z.2) atTop := by
  have h := tendstoUniformly_tsum
    (coefficient_mass_summable p r (lt_of_lt_of_le hr hp.r_le))
    (cutTerm_bound S T a b r hBS hBT p)
  have he : (fun z => ∑' i, cutTerm S T a b p i z)=
      (fun z => rectangle f S T z.1 z.2) := by
    funext z
    exact cut_series_eq f p a b R hp r hr S T hBS hBT z.1 z.2
  rw [he] at h
  exact h

/-- The nuclear operator constructed from the analytic coefficients. -/
def operator (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (a b : ℝ) (r : NNReal) (hBS : S⊆Set.Icc (a-r) (a+r))
    (hBT : T⊆Set.Icc (b-r) (b+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) :
    Foundations.NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  L2Series.operator (left S hS a r hBS p) (right T hT b r hBT)

/-- Analyticity on a ball, with a smaller measurable rectangle, gives the
integral action. -/
theorem integral_action (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r))
    (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => rectangle f S T x y*u y) μ ∧
      ((operator (μ:=μ) S T hS hT a b r hBS hBT p).toContinuousLinearMap u) x=
        ∫ y, rectangle f S T x y*u y ∂μ := by
  have hm := feature_mass_summable (μ:=μ) S T hS hT a b r hBS hBT p
    (lt_of_lt_of_le hr hp.r_le)
  obtain ⟨E,hE,hK⟩ := kernel_on_common_set (μ:=μ) f p a b R hp r hr S T hS hT hBS hBT
  filter_upwards [hE,L2Series.integral_action (left (μ:=μ) S hS a r hBS p)
    (right (μ:=μ) T hT b r hBT) hm u] with x hx hu
  have he : (fun y => L2Series.kernel (left (μ:=μ) S hS a r hBS p)
    (right (μ:=μ) T hT b r hBT) x y*u y)=ᵐ[μ]
      (fun y => rectangle f S T x y*u y) := by
    filter_upwards [hE] with y hy
    rw [hK x hx y hy]
  exact ⟨hu.1.congr he,hu.2.trans (integral_congr_ae he)⟩

/-- The trace of the analytic rectangle operator is the integral of
its diagonal, proved using the common full-measure representative set. -/
theorem trace_diagonal (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r)) :
    Foundations.HilbertTrace.trace (operator (μ:=μ) S T hS hT a b r hBS hBT p)=
      ∫ x, rectangle f S T x x ∂μ := by
  have hm := feature_mass_summable (μ:=μ) S T hS hT a b r hBS hBT p
    (lt_of_lt_of_le hr hp.r_le)
  obtain ⟨E,hE,hK⟩ := kernel_on_common_set (μ:=μ) f p a b R hp r hr S T hS hT hBS hBT
  apply (L2Series.trace_diagonal (left (μ:=μ) S hS a r hBS p)
    (right (μ:=μ) T hT b r hBT) hm).trans
  apply integral_congr_ae
  filter_upwards [hE] with x hx
  exact hK x hx x hx


/-- The analytic rectangle diagonal is integrable. -/
theorem diagonal_integrable (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r)) :
    Integrable (fun x => rectangle f S T x x) μ := by
  have hm := feature_mass_summable (μ:=μ) S T hS hT a b r hBS hBT p
    (lt_of_lt_of_le hr hp.r_le)
  obtain ⟨E,hE,hK⟩ := kernel_on_common_set (μ:=μ) f p a b R hp r hr S T hS hT hBS hBT
  apply (L2Series.kernel_diagonal_integrable (left (μ:=μ) S hS a r hBS p)
    (right (μ:=μ) T hT b r hBT) hm).congr
  filter_upwards [hE] with x hx
  exact hK x hx x hx

/-- Local real analyticity alone supplies a positive rectangle radius and a
nuclear integral operator, including the diagonal trace law. -/
theorem local_nuclear_kernel (f : ℝ × ℝ → ℂ) (a b : ℝ)
    (hf : AnalyticAt ℝ f (a,b)) :
    ∃ r : NNReal, 0<r ∧ ∀ (S T : Set ℝ) (_hS : MeasurableSet S) (_hT : MeasurableSet T),
      S⊆Set.Icc (a-r) (a+r) → T⊆Set.Icc (b-r) (b+r) →
      ∃ A : Foundations.NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ),
        (∀ u : Lp ℂ 2 μ, ∀ᵐ x ∂μ,
          Integrable (fun y => rectangle f S T x y*u y) μ ∧
          (A.toContinuousLinearMap u) x=∫ y, rectangle f S T x y*u y ∂μ) ∧
        Integrable (fun x => rectangle f S T x x) μ ∧
        Foundations.HilbertTrace.trace A=∫ x, rectangle f S T x x ∂μ := by
  rcases hf with ⟨p,R,hp⟩
  obtain ⟨q,hq0,hqR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let r : NNReal := q/2
  have hq : 0<q := by exact_mod_cast hq0
  have hr0 : 0<r := div_pos hq (by norm_num)
  have htwo : 2*r=q := by dsimp [r]; field_simp
  have hr : ((2*r : NNReal) : ENNReal)<R := by rw [htwo]; exact hqR
  refine ⟨r,hr0,?_⟩
  intro S T hS hT hBS hBT
  refine ⟨operator (μ:=μ) S T hS hT a b r hBS hBT p,?_,?_,?_⟩
  · exact integral_action f p a b R hp r hr S T hS hT hBS hBT
  · exact diagonal_integrable f p a b R hp r hr S T hS hT hBS hBT
  · exact trace_diagonal f p a b R hp r hr S T hS hT hBS hBT

/-- Arbitrary finite coefficient truncations converge in the nuclear norm. -/
theorem partial_tendsto (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (a b : ℝ) (r : NNReal) (hBS : S⊆Set.Icc (a-r) (a+r))
    (hBT : T⊆Set.Icc (b-r) (b+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (hr : ((2*r : NNReal) : ENNReal)<p.radius) :
    Tendsto (fun J : Finset Index => ∑ i∈J,
      L2Kernel.separated (left (μ:=μ) S hS a r hBS p i) (right (μ:=μ) T hT b r hBT i))
      atTop (𝓝 (operator (μ:=μ) S T hS hT a b r hBS hBT p)) :=
  (L2Series.separated_summable _ _ (feature_mass_summable S T hS hT a b r hBS hBT p hr)).hasSum

/-- Analytic-kernel Fredholm determinants converge uniformly on every
closed complex disk, including the zero disk. -/
theorem determinant_uniform (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (a b : ℝ) (r : NNReal) (hBS : S⊆Set.Icc (a-r) (a+r))
    (hBT : T⊆Set.Icc (b-r) (b+r))
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ)
    (hr : ((2*r : NNReal) : ENNReal)<p.radius) (d : ℝ) (hd : 0≤d) :
    TendstoUniformlyOn
      (fun J : Finset Index => Foundations.Fredholm.fredholmDet
        (∑ i∈J, L2Kernel.separated (left (μ:=μ) S hS a r hBS p i)
          (right (μ:=μ) T hT b r hBT i)))
      (Foundations.Fredholm.fredholmDet
        (operator (μ:=μ) S T hS hT a b r hBS hBT p)) atTop (Metric.closedBall 0 d) :=
by
  let A := operator (μ:=μ) S T hS hT a b r hBS hBT p
  let v := fun J : Finset Index => ∑ i∈J,
    L2Kernel.separated (left (μ:=μ) S hS a r hBS p i) (right (μ:=μ) T hT b r hBT i)
  have hv : Tendsto v atTop (𝓝 A) := partial_tendsto S T hS hT a b r hBS hBT p hr
  let L := ‖A‖+1
  have hAL : ‖A‖≤L := by dsimp only [L]; linarith
  let K := d*Real.exp (d*(2*L))
  have hK : 0≤K := mul_nonneg hd (Real.exp_pos _).le
  have hbound := (tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hs := (tendsto_iff_norm_sub_tendsto_zero.mp hv).eventually
    (gt_mem_nhds (by positivity : 0<ε/(K+1)))
  filter_upwards [hbound,hs] with J hJ hn
  intro z hz
  have hz' : ‖z‖≤d := by simpa using hz
  have hvL : ‖v J‖≤L := (norm_le_norm_sub_add (v J) A).trans (by dsimp only [L]; linarith)
  rw [dist_comm,dist_eq_norm]
  apply (Foundations.Fredholm.fredholmDet_disk_ball_bound (v J) A d L
    hd hvL hAL z hz').trans_lt
  have he := (lt_div_iff₀ (by positivity : 0<K+1)).mp hn
  change K*‖v J-A‖<ε
  nlinarith [norm_nonneg (v J-A)]
end GapLaw.IntegralKernel.PolynomialFeatures
