/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.TaylorGerm
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

noncomputable section
open Set Filter Metric
open scoped Topology
namespace GapLaw.Transverse

/-- Transverse derivatives in center and difference coordinates. -/
def jet (F : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => F
  | n+1 => fun z => fderiv ℝ (jet F n) z (0,1)

theorem analytic_jet {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hF : AnalyticAt ℝ F z) (n : ℕ) : AnalyticAt ℝ (jet F n) z := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    let ev := ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)
    exact (ev.analyticAt _).comp ih.fderiv

theorem jet_eq {F : ℝ × ℝ → ℝ} {c h : ℝ} (hF : AnalyticAt ℝ F (c,h)) (n : ℕ) :
    jet F n (c,h) = iteratedDeriv n (fun u => F (c,u)) h := by
  induction n generalizing h with
  | zero => simp [jet]
  | succ n ih =>
    have hc : ContinuousAt (fun u : ℝ => (c,u)) h := continuousAt_const.prodMk continuousAt_id
    have he : (fun u => jet F n (c,u)) =ᶠ[𝓝 h] iteratedDeriv n (fun u => F (c,u)) := by
      filter_upwards [hc.eventually hF.eventually_analyticAt] with u hu
      exact ih hu
    have hline : HasDerivAt (fun u : ℝ => (c,u)) (0,1) h :=
      (hasDerivAt_const h c).prodMk (hasDerivAt_id h)
    have hh := (analytic_jet hF n).differentiableAt.hasFDerivAt.comp_hasDerivAt h hline
    rw [iteratedDeriv_succ,← he.deriv_eq]
    exact hh.deriv.symm

theorem coefficient_analytic {F : ℝ × ℝ → ℝ} {c : ℝ}
    (hF : AnalyticAt ℝ F (c,0)) (n : ℕ) :
    AnalyticAt ℝ (fun x : ℝ => jet F n (x,0)) c :=
  (analytic_jet hF n).comp (f := fun x : ℝ => (x,0)) (analyticAt_id.prod analyticAt_const)

/-- Transverse flatness along the middle of a rectangle implies exact equality
on the entire rectangle, allowing the analytic radius to vary with the anchor. -/
theorem zero_of_all_jets {F : ℝ × ℝ → ℝ} {C H : Set ℝ} (hH : IsPreconnected H)
    (h₀ : (0:ℝ) ∈ H) (hF : AnalyticOnNhd ℝ F (C ×ˢ H))
    (hz : ∀ n, ∀ c ∈ C, jet F n (c,0) = 0) :
    EqOn F 0 (C ×ˢ H) := by
  rintro ⟨c,h⟩ ⟨hc,hh⟩
  let f := fun u : ℝ => F (c,u)
  have hf : AnalyticOnNhd ℝ f H := fun u hu => (hF (c,u) ⟨hc,hu⟩).curry_right
  have he : f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    apply GapLaw.IntegralKernel.TaylorGerm.eventuallyEq_of_taylor_eq (hf 0 h₀) analyticAt_const
    ext n
    simp only [GapLaw.IntegralKernel.TaylorGerm.coeff_taylor]
    rw [← jet_eq (hF (c,0) ⟨hc,h₀⟩) n,hz n c hc]
    simp
  exact hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hH h₀ he hh

/-- Reflection forces the parity of each nonzero coefficient. -/
theorem coefficient_parity {F : ℝ × ℝ → ℝ} {c ε : ℝ} {n : ℕ}
    (hF : AnalyticAt ℝ F (c,0))
    (hs : (fun u : ℝ => F (c,-u)) =ᶠ[𝓝 0] (fun u => ε * F (c,u)))
    (hn : jet F n (c,0) ≠ 0) : (-1 : ℝ)^n = ε := by
  have he := hs.iteratedDeriv_eq n
  rw [iteratedDeriv_comp_neg n (fun u : ℝ => F (c,u)) 0,neg_zero,iteratedDeriv_const_mul_field,← jet_eq hF] at he
  exact mul_right_cancel₀ hn (by simpa using he)

theorem simultaneous_nonzero {C : Set ℝ} (hC : IsOpen C) (hc : IsPreconnected C)
    {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f C) (hg : AnalyticOnNhd ℝ g C)
    (hfn : ∃ x ∈ C, f x ≠ 0) (hgn : ∃ x ∈ C, g x ≠ 0) :
    ∃ x ∈ C, f x * g x ≠ 0 := by
  by_contra! hz
  obtain ⟨x,hx,hfx⟩ := hfn
  obtain ⟨y,hy,hgy⟩ := hgn
  have he : g =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hC.mem_nhds hx,(hf x hx).continuousAt.eventually_ne hfx] with t ht hft
    exact (mul_eq_zero.mp (hz t ht)).resolve_left hft
  exact hgy (hg.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hc hx he hy)

/-- Taylor's theorem along a vertical segment with either orientation. Only
the first possibly nonzero derivative survives. -/
theorem lagrange_vertical {F : ℝ × ℝ → ℝ} {c h : ℝ} {n : ℕ} (hne : 0 ≠ h)
    (hF : ∀ u ∈ uIcc 0 h, AnalyticAt ℝ F (c,u))
    (hz : ∀ k ≤ n, jet F k (c,0) = 0) :
    ∃ u ∈ uIcc 0 h, F (c,h) = h^(n+1) * jet F (n+1) (c,u) / (n+1).factorial := by
  let f := fun u : ℝ => F (c,u)
  let S := uIcc 0 h
  have h0 : (0:ℝ) ∈ S := left_mem_uIcc
  have ha (u : ℝ) (hu : u ∈ S) : AnalyticAt ℝ f u := (hF u hu).curry_right
  have hs : ContDiffOn ℝ (n+1 : ℕ) f S := fun u hu => (ha u hu).contDiffAt.contDiffWithinAt
  have hu := uniqueDiffOn_uIcc hne
  have hder : DifferentiableOn ℝ (iteratedDerivWithin n f S) (uIoo 0 h) :=
    (hs.differentiableOn_iteratedDerivWithin (by exact_mod_cast n.lt_succ_self) hu).mono uIoo_subset_uIcc_self
  obtain ⟨u,huO,he⟩ := taylor_mean_remainder_lagrange hne
    (hs.of_le (by exact_mod_cast n.le_succ)) hder
  have hum : u ∈ S := uIoo_subset_uIcc_self huO
  have hp : taylorWithinEval f n S 0 h = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (ha 0 h0).contDiffAt h0,
      ← jet_eq (hF 0 h0), hz k (by simpa using hk)]
    simp
  change f h - taylorWithinEval f n S 0 h = iteratedDerivWithin (n+1) f S u * _ / _ at he
  rw [hp,sub_zero,iteratedDerivWithin_eq_iteratedDeriv hu (ha u hum).contDiffAt hum,
    ← jet_eq (hF u hum),sub_zero] at he
  exact ⟨u,hum,by simpa only [mul_comm] using he⟩

end GapLaw.Transverse

namespace GapLaw.Transverse

/-- The transverse Taylor quotient, filled in by the leading coefficient on the
diagonal. Joint continuity there gives uniform asymptotics on shrinking cubes. -/
def quotient (F : ℝ × ℝ → ℝ) (m : ℕ) (z : ℝ × ℝ) : ℝ :=
  if z.2 = 0 then jet F m (z.1,0) / m.factorial else F z / z.2^m

theorem factor {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {m : ℕ}
    (h0 : F (z.1,0) = 0) (hm : 0 < m) : F z = z.2^m * quotient F m z := by
  rcases z with ⟨c,h⟩
  by_cases hh : h = 0
  · subst h
    simpa [quotient,hm.ne'] using h0
  · simp [quotient,hh]
    field_simp

theorem continuousAt_quotient {F : ℝ × ℝ → ℝ} {C H : Set ℝ} {a : ℝ} {n : ℕ}
    (hc : C ∈ 𝓝 a) (hh : H ∈ 𝓝 (0:ℝ)) (hH : H.OrdConnected)
    (hF : AnalyticOnNhd ℝ F (C ×ˢ H))
    (hz : ∀ k ≤ n, ∀ c ∈ C, jet F k (c,0) = 0) :
    ContinuousAt (quotient F (n+1)) (a,0) := by
  let j := fun z : ℝ × ℝ => jet F (n+1) z / (n+1).factorial
  have hj : ContinuousAt j (a,0) :=
    ((analytic_jet (hF _ ⟨mem_of_mem_nhds hc,mem_of_mem_nhds hh⟩) (n+1)).div_const).continuousAt
  have he : ∀ᶠ z in 𝓝 (a,(0:ℝ)), ∃ u ∈ uIcc (0:ℝ) z.2,
      quotient F (n+1) z = j (z.1,u) := by
    filter_upwards [prod_mem_nhds hc hh] with z hmem
    obtain ⟨c,h⟩ := z
    by_cases h0 : 0 = h
    · subst h
      exact ⟨0,left_mem_uIcc,by simp [quotient,j]⟩
    · have hsub := hH.uIcc_subset (mem_of_mem_nhds hh) hmem.2
      obtain ⟨u,hu,he⟩ := lagrange_vertical h0 (fun t ht => hF _ ⟨hmem.1,hsub ht⟩)
        (fun k hk => hz k hk c hmem.1)
      refine ⟨u,hu,?_⟩
      have hn : h ≠ 0 := Ne.symm h0
      simp only [quotient,hn,if_false,j]
      rw [he]
      field_simp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hjδ⟩ := Metric.continuousAt_iff.mp hj ε hε
  filter_upwards [he,Metric.ball_mem_nhds (a,(0:ℝ)) hδ] with z hz hdist
  obtain ⟨u,hu,hu'⟩ := hz
  rw [hu']
  have hleft : quotient F (n+1) (a,0) = j (a,0) := by simp [quotient,j]
  rw [hleft]
  apply hjδ
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hdist
  rw [Prod.dist_eq,max_lt_iff]
  have hle : dist u 0 ≤ dist z.2 0 := by simpa only [dist_comm (0:ℝ)] using Real.dist_left_le_of_mem_uIcc hu
  exact ⟨hdist.1,hle.trans_lt hdist.2⟩

end GapLaw.Transverse

namespace GapLaw.Transverse

theorem quotient_continuousOn {F : ℝ × ℝ → ℝ} {C H : Set ℝ} {n : ℕ}
    (hc : IsOpen C) (hh : IsOpen H) (h0 : (0:ℝ) ∈ H) (hH : H.OrdConnected)
    (hF : AnalyticOnNhd ℝ F (C ×ˢ H))
    (hz : ∀ k ≤ n, ∀ c ∈ C, jet F k (c,0) = 0) :
    ContinuousOn (quotient F (n+1)) (C ×ˢ H) := by
  rintro ⟨c,h⟩ ⟨hc',hh'⟩
  apply ContinuousAt.continuousWithinAt
  by_cases hzero : h = 0
  · subst h
    exact continuousAt_quotient (hc.mem_nhds hc') (hh.mem_nhds h0) hH hF hz
  · have he : quotient F (n+1) =ᶠ[𝓝 (c,h)] (fun w => F w / w.2^(n+1)) := by
      filter_upwards [continuousAt_snd.eventually_ne hzero] with w hw
      simp [quotient,hw]
    exact (((hF (c,h) ⟨hc',hh'⟩).continuousAt.div (continuousAt_snd.pow _) (pow_ne_zero _ hzero))).congr he.symm

/-- Either every vertical germ is zero, or there is a least degree, attained
at some center. The lower coefficients vanish throughout the anchor interval. -/
theorem finite_order_or_flat (F : ℝ × ℝ → ℝ) (C : Set ℝ) :
    (∀ n, ∀ c ∈ C, jet F n (c,0) = 0) ∨
    ∃ m : ℕ, (∃ c ∈ C, jet F m (c,0) ≠ 0) ∧
      ∀ k < m, ∀ c ∈ C, jet F k (c,0) = 0 := by
  classical
  by_cases flat : ∀ n, ∀ c ∈ C, jet F n (c,0) = 0
  · exact Or.inl flat
  · push Not at flat
    refine Or.inr ⟨Nat.find flat,Nat.find_spec flat,?_⟩
    intro k hk c hc
    by_contra hn
    exact (Nat.find_min flat hk) ⟨c,hc,hn⟩

end GapLaw.Transverse
