/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.Polar
import Mathlib.Topology.TietzeExtension

noncomputable section
open Set Filter Metric
open scoped Topology
namespace GapLaw

def ampDiff (K L : Kernel) (z : ℝ × ℝ) := amplitude K z - amplitude L z
def angleSum (K L : Kernel) (z : ℝ × ℝ) := angle K z + angle L z
def angleDiff (K L : Kernel) (z : ℝ × ℝ) := angle K z - angle L z

theorem extend_continuous_germ {X : Type*} [PseudoMetricSpace X] [NormalSpace X]
    {x : X} {s : Set X} {f : X → ℝ} (hs : s ∈ 𝓝 x) (hf : ContinuousOn f s) :
    ∃ g : C(X,ℝ), f =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hs
  let T := closedBall x (r/2)
  have hTs : T ⊆ s := fun _ hy => hb (lt_of_le_of_lt hy (by linarith : r/2 < r))
  let F : C(T,ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp (hf.mono hTs)⟩
  obtain ⟨g,hg⟩ := F.exists_restrict_eq isClosed_closedBall
  refine ⟨g,?_⟩
  filter_upwards [closedBall_mem_nhds x (by linarith : 0 < r/2)] with y hy
  exact (DFunLike.congr_fun hg (⟨y,hy⟩ : T)).symm

/-- A common real polar chart in center and difference coordinates. -/
structure PolarChart (U C H : Set ℝ) (K L : Kernel) : Prop where
  domain : ∀ z ∈ C ×ˢ H, endpoints z ∈ U ×ˢ U
  positive : ∀ z ∈ C ×ˢ H, 0 < (K (endpoints z)).re ∧ 0 < (L (endpoints z)).re

theorem exists_polar_chart {U : Set ℝ} (hU : IsOpen U) {K L : Kernel}
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L) {a : ℝ} (ha : a ∈ U) :
    ∃ b > (0:ℝ), PolarChart U (ball a b) (ball 0 b) K L := by
  have he : endpoints (a,0) = (a,a) := by simp [endpoints]
  have nearU := (endpoints_analytic (a,0)).continuousAt.eventually
    ((hU.prod hU).mem_nhds (show endpoints (a,0) ∈ U ×ˢ U from he ▸ ⟨ha,ha⟩))
  have pos {T : Kernel} (hT : AnalyticHermitian U T) :
      ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < (T (endpoints z)).re := by
    have hTc : ContinuousAt (fun z => (T (endpoints z)).re) (a,0) :=
      Complex.continuous_re.continuousAt.comp (((hT.analytic _ (he ▸ ⟨ha,ha⟩)).comp
        (endpoints_analytic (a,0))).continuousAt)
    exact continuousAt_const.eventually_lt hTc (he ▸ hT.diagonal_pos a ha)
  obtain ⟨b,hb,hrect⟩ := Metric.mem_nhds_iff.mp (nearU.and ((pos hK).and (pos hL)))
  have sub : ball a b ×ˢ ball 0 b ⊆ ball (a,(0:ℝ)) b := by
    intro z hz
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hz.1,hz.2⟩
  exact ⟨b,hb,⟨fun _ hz => (hrect (sub hz)).1,fun _ hz => (hrect (sub hz)).2⟩⟩

theorem PolarChart.analytic {U C H : Set ℝ} {K L : Kernel}
    (chart : PolarChart U C H K L) (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L) :
    AnalyticOnNhd ℝ (amplitude L) (C ×ˢ H) ∧
      AnalyticOnNhd ℝ (ampDiff K L) (C ×ˢ H) ∧ AnalyticOnNhd ℝ (angleSum K L) (C ×ˢ H) ∧
      AnalyticOnNhd ℝ (angleDiff K L) (C ×ˢ H) := by
  have hk z hz := polar_analytic (hK.analytic _ (chart.domain z hz)) (chart.positive z hz).1
  have hl z hz := polar_analytic (hL.analytic _ (chart.domain z hz)) (chart.positive z hz).2
  exact ⟨fun z hz => (hl z hz).1, fun z hz => (hk z hz).1.sub (hl z hz).1,
    fun z hz => (hk z hz).2.add (hl z hz).2, fun z hz => (hk z hz).2.sub (hl z hz).2⟩

/-- Local continuous representatives of the amplitude and the three divided
differences. Each representative can be evaluated on arbitrary rescaled cubes. -/
structure PolarModel (K L : Kernel) (a : ℝ) (e r s : ℕ) where
  base : C(ℝ × ℝ,ℝ)
  magnitude : C(ℝ × ℝ,ℝ)
  plus : C(ℝ × ℝ,ℝ)
  minus : C(ℝ × ℝ,ℝ)
  agree : ∀ᶠ z in 𝓝 (a,(0:ℝ)),
    amplitude L z = base z ∧ ampDiff K L z = z.2^e*magnitude z ∧
    angleSum K L z = z.2^r*plus z ∧ angleDiff K L z = z.2^s*minus z
  magnitude_coeff : magnitude (a,0) = Transverse.jet (ampDiff K L) e (a,0) / e.factorial
  plus_coeff : plus (a,0) = Transverse.jet (angleSum K L) r (a,0) / r.factorial
  minus_coeff : minus (a,0) = Transverse.jet (angleDiff K L) s (a,0) / s.factorial

theorem exists_polar_model {U C H : Set ℝ} {K L : Kernel} {a : ℝ} {e r s : ℕ}
    (hC : IsOpen C) (hH : IsOpen H) (hHc : H.OrdConnected) (ha : a ∈ C) (h0 : (0:ℝ) ∈ H)
    (chart : PolarChart U C H K L) (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    (he : 0 < e) (hr : 0 < r) (hs : 0 < s)
    (hE : ∀ k < e, ∀ c ∈ C, Transverse.jet (ampDiff K L) k (c,0) = 0)
    (hR : ∀ k < r, ∀ c ∈ C, Transverse.jet (angleSum K L) k (c,0) = 0)
    (hS : ∀ k < s, ∀ c ∈ C, Transverse.jet (angleDiff K L) k (c,0) = 0) :
    Nonempty (PolarModel K L a e r s) := by
  obtain ⟨hb,hE',hR',hS'⟩ := chart.analytic hK hL
  have hrect := prod_mem_nhds (hC.mem_nhds ha) (hH.mem_nhds h0)
  have extendFactor {F : ℝ × ℝ → ℝ} {m : ℕ} (hm : 0 < m) (hF : AnalyticOnNhd ℝ F (C ×ˢ H))
      (hz : ∀ k < m, ∀ c ∈ C, Transverse.jet F k (c,0) = 0) :
      ∃ q : C(ℝ × ℝ,ℝ), (∀ᶠ z in 𝓝 (a,(0:ℝ)), F z = z.2^m*q z) ∧
        q (a,0) = Transverse.jet F m (a,0) / m.factorial := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hq := Transverse.quotient_continuousOn hC hH h0 hHc hF
      (fun k hk => hz k (Nat.lt_succ_of_le hk))
    obtain ⟨q,heq⟩ := extend_continuous_germ hrect hq
    refine ⟨q,?_,by simpa [Transverse.quotient] using heq.eq_of_nhds.symm⟩
    filter_upwards [heq,hrect] with z hqz hz'
    rw [← hqz]
    exact Transverse.factor (hz 0 hm _ hz'.1) hm
  obtain ⟨b,hb⟩ := extend_continuous_germ hrect hb.continuousOn
  obtain ⟨v,hv,hv0⟩ := extendFactor he hE' hE
  obtain ⟨p,hp,hp0⟩ := extendFactor hr hR' hR
  obtain ⟨m,hm,hm0⟩ := extendFactor hs hS' hS
  exact ⟨⟨b,v,p,m,hb.and (hv.and (hp.and hm)),hv0,hp0,hm0⟩⟩

end GapLaw
