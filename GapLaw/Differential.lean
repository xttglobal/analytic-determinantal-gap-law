/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.Kernel
import GapLaw.Primitive

noncomputable section
open Set Filter Metric
open scoped Topology ComplexConjugate
namespace GapLaw

def partial₁ (K : Kernel) (x y : ℝ) : ℂ := fderiv ℝ K (x,y) (1,0)

def velocity (K : Kernel) (x : ℝ) : ℝ := (partial₁ K x x).im

theorem partial₁_hasDerivAt {K : Kernel} {x y : ℝ} (h : AnalyticAt ℝ K (x,y)) :
    HasDerivAt (fun t => K (t,y)) (partial₁ K x y) x := by
  have hp : HasDerivAt (fun t : ℝ => (t,y)) (1,0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt x hp

theorem velocity_analytic {U : Set ℝ} {K : Kernel} (h : AnalyticOnNhd ℝ K (U ×ˢ U)) :
    AnalyticOnNhd ℝ (velocity K) U := by
  intro x hx
  have hd := (h (x,x) ⟨hx,hx⟩).fderiv
  let ev := ContinuousLinearMap.apply ℝ ℂ ((1,0) : ℝ × ℝ)
  exact (Complex.imCLM.analyticAt _).comp ((ev.analyticAt _).comp
    (hd.comp (f := fun w : ℝ => (w,w)) (analyticAt_id.prod analyticAt_id)))

theorem diagonal_real {U : Set ℝ} {K : Kernel} (hK : AnalyticHermitian U K)
    {x : ℝ} (hx : x ∈ U) : ((K (x,x)).re : ℂ) = K (x,x) :=
  Complex.conj_eq_iff_re.mp (hK.hermitian x hx x hx).symm

theorem phase_hasDerivAt {χ : ℝ → ℝ} {v x : ℝ} (h : HasDerivAt χ v x) :
    HasDerivAt (phase χ) (Complex.I * (v:ℂ) * phase χ x) x := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h
  have hm := hc.const_mul Complex.I
  have he := hm.cexp
  unfold phase
  simpa [Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using he

theorem gauge_hasDerivAt {K : Kernel} {χ : ℝ → ℝ} {v x y : ℝ}
    (hχ : HasDerivAt χ v x) (hK : AnalyticAt ℝ K (x,y)) :
    HasDerivAt (fun t => gauge χ K (t,y))
      (Complex.I * (v:ℂ) * gauge χ K (x,y) +
        phase χ x * (phase χ y)⁻¹ * partial₁ K x y) x := by
  have hh := ((phase_hasDerivAt hχ).mul_const ((phase χ y)⁻¹)).mul (partial₁_hasDerivAt hK)
  unfold gauge
  convert hh using 1 <;> first | rfl | ring

@[simp] theorem gauge_self (χ : ℝ → ℝ) (K : Kernel) (x : ℝ) :
    gauge χ K (x,x) = K (x,x) := by simp [gauge,phase]

/-- The first-argument Wronskian after multiplication by the diagonal density.
The two kernels are compared with their common diagonal as a separate condition. -/
def DifferentialTest (U : Set ℝ) (K T : Kernel) : Prop :=
  (∀ x ∈ U, K (x,x) = T (x,x)) ∧
    ∀ x ∈ U, ∀ y ∈ U, ((K (x,x)).re : ℂ) *
      (T (x,y) * partial₁ K x y - K (x,y) * partial₁ T x y) =
      Complex.I * ((velocity K x - velocity T x : ℝ) : ℂ) * K (x,y) * T (x,y)

end GapLaw

namespace GapLaw

theorem differentialTest_of_gauge {U : Set ℝ} {K T : Kernel} {χ : ℝ → ℝ}
    (hU : IsOpen U) (hK : AnalyticHermitian U K) (hT : AnalyticHermitian U T)
    (hχ : AnalyticOnNhd ℝ χ U) (he : EqOn K (gauge χ T) (U ×ˢ U)) :
    DifferentialTest U K T := by
  have diag (x : ℝ) (hx : x ∈ U) := (he (show (x,x) ∈ U ×ˢ U from ⟨hx,hx⟩)).trans (gauge_self χ T x)
  refine ⟨diag,?_⟩
  intro x hx
  let v := deriv χ x
  have hh (y : ℝ) (hy : y ∈ U) :
      partial₁ K x y = Complex.I * (v:ℂ) * K (x,y) +
        phase χ x * (phase χ y)⁻¹ * partial₁ T x y := by
    have de := gauge_hasDerivAt ((hχ x hx).differentiableAt.hasDerivAt) (hT.analytic _ ⟨hx,hy⟩)
    have heq : (fun t => K (t,y)) =ᶠ[𝓝 x] (fun t => gauge χ T (t,y)) := by
      filter_upwards [hU.mem_nhds hx] with t ht
      exact he ⟨ht,hy⟩
    rw [← he (show (x,y) ∈ U ×ˢ U from ⟨hx,hy⟩)] at de
    exact (partial₁_hasDerivAt (hK.analytic _ ⟨hx,hy⟩)).unique (de.congr_of_eventuallyEq heq)
  have atDiag := hh x hx
  simp only [phase, mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul] at atDiag
  have hv : velocity K x - velocity T x = v * (K (x,x)).re := by
    have hi := congrArg Complex.im atDiag
    simp [velocity,Complex.mul_im,Complex.mul_re] at hi ⊢
    linarith
  intro y hy
  rw [hh y hy, hv, Complex.ofReal_mul]
  have hvxy := he (show (x,y) ∈ U ×ˢ U from ⟨hx,hy⟩)
  unfold gauge at hvxy
  rw [hvxy]
  ring

theorem gauge_of_differentialTest {U : Set ℝ} {K T : Kernel} (hU : IsOpen U)
    (hc : U.OrdConnected) (hK : AnalyticHermitian U K) (hT : AnalyticHermitian U T)
    (hd : DifferentialTest U K T) :
    ∃ χ : ℝ → ℝ, AnalyticOnNhd ℝ χ U ∧ EqOn K (gauge χ T) (U ×ˢ U) := by
  let p := fun x : ℝ => (K (x,x)).re
  let v := fun x : ℝ => (velocity K x - velocity T x) / p x
  have hp : AnalyticOnNhd ℝ p U := fun x hx =>
    (Complex.reCLM.analyticAt _).comp ((hK.analytic (x,x) ⟨hx,hx⟩).comp
      (f := fun w : ℝ => (w,w)) (analyticAt_id.prod analyticAt_id))
  have hva : AnalyticOnNhd ℝ v U := fun x hx =>
    (((velocity_analytic hK.analytic) x hx).sub ((velocity_analytic hT.analytic) x hx)).div
      (hp x hx) (hK.diagonal_pos x hx).ne'
  obtain ⟨χ,hχ,hder⟩ := exists_analytic_primitive hU hc hva
  let G := gauge χ T
  have hG := analytic_gauge hχ hT.analytic
  refine ⟨χ,hχ,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have hg0 : G (y,y) ≠ 0 := by
    change gauge χ T (y,y) ≠ 0
    rw [gauge_self]
    exact fun h => (hT.diagonal_pos y hy).ne' (by simp [h])
  have hrow : ContinuousAt (fun w : ℝ => G (w,y)) y :=
    (partial₁_hasDerivAt (hG (y,y) ⟨hy,hy⟩)).continuousAt
  have hdisk : ∀ᶠ w in 𝓝 y, w ∈ U ∧ G (w,y) ≠ 0 :=
    Filter.Eventually.and (hU.mem_nhds hy) (hrow.eventually_ne hg0)
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp hdisk
  let q := fun w : ℝ => K (w,y) / G (w,y)
  have hq (w : ℝ) (hw : w ∈ ball y r) : HasDerivAt q 0 w := by
    obtain ⟨hwU,hne⟩ := hrb hw
    have hkg := (partial₁_hasDerivAt (hK.analytic _ ⟨hwU,hy⟩)).div
      (gauge_hasDerivAt (hder w hwU) (hT.analytic _ ⟨hwU,hy⟩)) hne
    have hf := hd.2 w hwU y hy
    have hp0 : (p w : ℂ) ≠ 0 := by exact_mod_cast (hK.diagonal_pos w hwU).ne'
    have hmul : (p w : ℂ) * (v w : ℂ) = ((velocity K w - velocity T w : ℝ) : ℂ) := by
      dsimp [v]
      push_cast
      field_simp
    change (p w : ℂ) * _ = _ at hf
    rw [← hmul] at hf
    have hwr : T (w,y) * partial₁ K w y - K (w,y) * partial₁ T w y =
        Complex.I * (v w:ℂ) * K (w,y) * T (w,y) := by
      apply mul_left_cancel₀ hp0
      linear_combination hf
    change HasDerivAt ((fun t => K (t,y)) / fun t => gauge χ T (t,y)) 0 w
    convert hkg using 1 <;> first | rfl | skip
    apply Eq.symm
    apply (div_eq_zero_iff).mpr
    left
    unfold gauge
    linear_combination (phase χ w * (phase χ y)⁻¹) * hwr
  have heqOn : EqOn q (fun _ => (1:ℂ)) (ball y r) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball y r).isPreconnected
      (fun w hw => (hq w hw).differentiableAt.differentiableWithinAt)
      (fun w _ => differentiableWithinAt_const (1:ℂ))
      (fun w hw => (hq w hw).deriv.trans (deriv_const w (1:ℂ)).symm)
      (mem_ball_self hr) (by simp [q,G,hd.1 y hy,show T (y,y) ≠ 0 by simpa [G] using hg0])
  have loc : (fun w : ℝ => K (w,y)) =ᶠ[𝓝 y] (fun w : ℝ => G (w,y)) := by
    filter_upwards [ball_mem_nhds y hr] with w hw
    exact (div_eq_one_iff_eq (hrb hw).2).mp (heqOn hw)
  have row {F : Kernel} (hf : AnalyticOnNhd ℝ F (U ×ˢ U)) :
      AnalyticOnNhd ℝ (fun w : ℝ => F (w,y)) U := fun w hw =>
    (hf (w,y) ⟨hw,hy⟩).comp (f := fun s : ℝ => (s,y)) (analyticAt_id.prod analyticAt_const)
  exact (row hK.analytic).eqOn_of_preconnected_of_eventuallyEq (row hG)
    hc.isPreconnected hy loc hx

end GapLaw

namespace GapLaw

theorem AnalyticHermitian.transpose {U : Set ℝ} {T : Kernel} (hT : AnalyticHermitian U T) :
    AnalyticHermitian U (GapLaw.transpose T) where
  analytic := fun w hw => (hT.analytic (w.2,w.1) ⟨hw.2,hw.1⟩).comp
    (f := fun v : ℝ × ℝ => (v.2,v.1)) (analyticAt_snd.prod analyticAt_fst)
  hermitian := fun _ hx _ hy => hT.hermitian _ hy _ hx
  diagonal_pos := hT.diagonal_pos

theorem equivalent_iff_differentialTest {U : Set ℝ} {K L : Kernel}
    (hU : IsOpen U) (hc : U.OrdConnected) (hK : AnalyticHermitian U K)
    (hL : AnalyticHermitian U L) : EquivalentOn U K L ↔
      DifferentialTest U K L ∨ DifferentialTest U K (transpose L) := by
  constructor
  · rintro ⟨χ,hχ,h | h⟩
    · exact Or.inl (differentialTest_of_gauge hU hK hL hχ h)
    · exact Or.inr (differentialTest_of_gauge hU hK hL.transpose hχ h)
  · rintro (h | h)
    · obtain ⟨χ,hχ,he⟩ := gauge_of_differentialTest hU hc hK hL h
      exact ⟨χ,hχ,Or.inl he⟩
    · obtain ⟨χ,hχ,he⟩ := gauge_of_differentialTest hU hc hK hL.transpose h
      exact ⟨χ,hχ,Or.inr he⟩

/-- The normalized analytic Hermitian kernel has vanishing imaginary
first-argument derivative along the entire diagonal. -/
theorem exists_normalized_gauge {U : Set ℝ} {K : Kernel} (hU : IsOpen U)
    (hc : U.OrdConnected) (hK : AnalyticHermitian U K) :
    ∃ χ : ℝ → ℝ, AnalyticOnNhd ℝ χ U ∧
      AnalyticHermitian U (gauge χ K) ∧ ∀ x ∈ U, velocity (gauge χ K) x = 0 := by
  let v := fun x => -velocity K x / (K (x,x)).re
  have hva : AnalyticOnNhd ℝ v U := by
    intro x hx
    exact ((velocity_analytic hK.analytic x hx).neg).div
      ((Complex.reCLM.analyticAt _).comp ((hK.analytic (x,x) ⟨hx,hx⟩).comp
        (f := fun w : ℝ => (w,w)) (analyticAt_id.prod analyticAt_id))) (hK.diagonal_pos x hx).ne'
  obtain ⟨χ,hχ,hv⟩ := exists_analytic_primitive hU hc hva
  have ha := analytic_gauge hχ hK.analytic
  refine ⟨χ,hχ,⟨ha,?_,?_⟩,?_⟩
  · intro x hx y hy
    have hphase (w : ℝ) : conj (phase χ w) = (phase χ w)⁻¹ := by
      simp [phase,← Complex.exp_conj,← Complex.exp_neg]
    simp [gauge,map_mul,hphase,hK.hermitian x hx y hy,mul_comm]
  · intro x hx
    simpa using hK.diagonal_pos x hx
  · intro x hx
    have hd := (partial₁_hasDerivAt (ha (x,x) ⟨hx,hx⟩)).unique
      (gauge_hasDerivAt (hv x hx) (hK.analytic (x,x) ⟨hx,hx⟩))
    simp only [gauge_self,phase,mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul] at hd
    change (partial₁ (gauge χ K) x x).im = 0
    rw [hd]
    simp [Complex.mul_im,Complex.mul_re,v,velocity,(hK.diagonal_pos x hx).ne']

end GapLaw
