/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.Differential
import GapLaw.Transverse
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
open Set Filter Metric
open scoped Topology ComplexConjugate

namespace GapLaw

def endpoints (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2/2,z.1 - z.2/2)

def amplitude (K : Kernel) (z : ℝ × ℝ) : ℝ := ‖K (endpoints z)‖

def angle (K : Kernel) (z : ℝ × ℝ) : ℝ := (K (endpoints z)).arg

theorem polar_repr (K : Kernel) (z : ℝ × ℝ) :
    (amplitude K z : ℂ) * Complex.exp ((angle K z : ℂ) * Complex.I) = K (endpoints z) :=
  Complex.norm_mul_exp_arg_mul_I _

theorem endpoints_analytic (z : ℝ × ℝ) : AnalyticAt ℝ endpoints z :=
  (analyticAt_fst.add (analyticAt_snd.div_const)).prod
    (analyticAt_fst.sub (analyticAt_snd.div_const))

theorem polar_analytic {K : Kernel} {z : ℝ × ℝ}
    (hK : AnalyticAt ℝ K (endpoints z)) (hp : 0 < (K (endpoints z)).re) :
    AnalyticAt ℝ (amplitude K) z ∧ AnalyticAt ℝ (angle K) z := by
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inl hp)
  have hlog : AnalyticAt ℝ (fun w => Complex.log (K (endpoints w))) z :=
    (analyticAt_clog hs).restrictScalars.comp (f := fun w => K (endpoints w)) (hK.comp (endpoints_analytic z))
  have hExp := analyticAt_rexp.comp ((Complex.reCLM.analyticAt _).comp hlog)
  have hpos := (hK.comp (endpoints_analytic z)).continuousAt.eventually_ne (Complex.slitPlane_ne_zero hs)
  refine ⟨hExp.congr ?_,?_⟩
  · filter_upwards [hpos] with u hu
    change Real.exp (Complex.log (K (endpoints u))).re = ‖K (endpoints u)‖
    rw [Complex.log_re]
    exact Real.exp_log (norm_pos_iff.mpr hu)
  · unfold angle
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using
      (Complex.imCLM.analyticAt _).comp hlog

theorem polar_reflect {U : Set ℝ} {K : Kernel} (hK : AnalyticHermitian U K) {c h : ℝ}
    (hx : c+h/2 ∈ U) (hy : c-h/2 ∈ U) (hp : 0 < (K (endpoints (c,h))).re) :
    amplitude K (c,-h) = amplitude K (c,h) ∧ angle K (c,-h) = -angle K (c,h) := by
  have he : endpoints (c,-h) = (c-h/2,c+h/2) := by ext <;> simp [endpoints] <;> ring
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inl hp)
  have hl := congrArg Complex.im (Complex.log_conj (K (endpoints (c,h))) (Complex.slitPlane_arg_ne_pi hs))
  unfold amplitude angle
  rw [he,hK.hermitian _ hx _ hy]
  exact ⟨Complex.norm_conj _,by simpa [Complex.log_im,endpoints] using hl⟩

theorem polar_diagonal {U : Set ℝ} {K : Kernel} (hK : AnalyticHermitian U K) {c : ℝ} (hc : c ∈ U) :
    amplitude K (c,0) = (K (c,c)).re ∧ angle K (c,0) = 0 := by
  simp only [amplitude,angle,endpoints,zero_div,add_zero,sub_zero]
  exact ⟨(congrArg norm (diagonal_real hK hc).symm).trans (Complex.norm_of_nonneg (hK.diagonal_pos c hc).le),
    (congrArg Complex.arg (diagonal_real hK hc).symm).trans (Complex.arg_ofReal_of_nonneg (hK.diagonal_pos c hc).le)⟩

/-- Hermitian symmetry identifies the two partial derivatives once the
imaginary diagonal connection has been removed. -/
theorem normalized_transverse_deriv {U : Set ℝ} {K : Kernel} (hU : IsOpen U)
    (hK : AnalyticHermitian U K) {c : ℝ} (hc : c ∈ U) (hv : velocity K c = 0) :
    HasDerivAt (fun h : ℝ => K (endpoints (c,h))) 0 0 := by
  have hf := (hK.analytic (c,c) ⟨hc,hc⟩).differentiableAt.hasFDerivAt
  have hy : HasDerivAt (fun t : ℝ => (c,t)) (0,1) c :=
    (hasDerivAt_const c c).prodMk (hasDerivAt_id c)
  have h₂ := hf.comp_hasDerivAt c hy
  have h₁ := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt c (partial₁_hasDerivAt (hK.analytic (c,c) ⟨hc,hc⟩))
  have he : (fun t : ℝ => K (c,t)) =ᶠ[𝓝 c] (fun t => conj (K (t,c))) := by
    filter_upwards [hU.mem_nhds hc] with t ht
    exact hK.hermitian t ht c hc
  have hconj : conj (partial₁ K c c) = partial₁ K c c := Complex.conj_eq_iff_im.mpr hv
  have hsame : fderiv ℝ K (c,c) (0,1) = fderiv ℝ K (c,c) (1,0) :=
    (h₂.unique (h₁.congr_of_eventuallyEq he)).trans hconj
  have hept : HasDerivAt (fun h : ℝ => endpoints (c,h)) ((1/2:ℝ),-(1/2:ℝ)) 0 := by
    have hhalf := (hasDerivAt_id (0:ℝ)).div_const 2
    have hp : HasDerivAt (fun h : ℝ => c+h/2) (1/2:ℝ) 0 := hhalf.const_add c
    have hm : HasDerivAt (fun h : ℝ => c-h/2) (-(1/2):ℝ) 0 := by
      convert (hasDerivAt_const (0:ℝ) c).sub hhalf using 1 <;> first | rfl | ring
    exact hp.prodMk hm
  have hz : endpoints (c,0) = (c,c) := by simp [endpoints]
  have hh := hf.comp_hasDerivAt_of_eq (0:ℝ) hept hz.symm
  have hvect : ((1/2:ℝ),-(1/2:ℝ)) = (1/2:ℝ) • ((1,0) - (0,1) : ℝ × ℝ) := by ext <;> norm_num
  rw [hvect,map_smul,map_sub,hsame,sub_self,smul_zero] at hh
  exact hh

theorem normalized_first_angle {U : Set ℝ} {K : Kernel} (hU : IsOpen U)
    (hK : AnalyticHermitian U K) {c : ℝ} (hc : c ∈ U) (hv : velocity K c = 0) :
    Transverse.jet (angle K) 1 (c,0) = 0 := by
  have he : endpoints (c,0) = (c,c) := by simp [endpoints]
  have hp : 0 < (K (endpoints (c,0))).re := he ▸ hK.diagonal_pos c hc
  have hk := he ▸ hK.analytic (c,c) ⟨hc,hc⟩
  have harg := (polar_analytic hk hp).2
  have hloc : AnalyticAt ℝ Complex.log (K (endpoints (c,0))) := (analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hp))).restrictScalars
  have hd := hloc.differentiableAt.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (normalized_transverse_deriv hU hK hc hv)
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  rw [Transverse.jet_eq harg,iteratedDeriv_one]
  simpa [angle,Function.comp_def,Complex.log_im] using him.deriv

end GapLaw
