/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.LocalModel

noncomputable section
open Set Filter Metric
open scoped Topology

namespace GapLaw.Transverse

/-- The first nonzero normal derivative is attained somewhere along the interval
of anchors. All lower normal derivatives vanish along the entire interval. -/
structure FirstJet (F : ℝ × ℝ → ℝ) (C : Set ℝ) (n : ℕ) : Prop where
  attained : ∃ a ∈ C, jet F n (a, 0) ≠ 0
  lower : ∀ j < n, ∀ a ∈ C, jet F j (a, 0) = 0

theorem firstJet_or_zero {C H : Set ℝ} {F : ℝ × ℝ → ℝ}
    (hH : IsPreconnected H) (h0 : (0 : ℝ) ∈ H)
    (hF : AnalyticOnNhd ℝ F (C ×ˢ H)) :
    EqOn F 0 (C ×ˢ H) ∨ ∃ n, FirstJet F C n := by
  rcases finite_order_or_flat F C with flat | ⟨n, hn, hlow⟩
  · exact Or.inl (zero_of_all_jets hH h0 hF flat)
  · exact Or.inr ⟨n, hn, hlow⟩

end GapLaw.Transverse

namespace GapLaw
open Transverse

/-- The normal jets in a normalized Hermitian polar chart have a sharp parity
alternative. A flat field is zero on the whole chart, while the indicated
positive degree is attained and lower degrees vanish along all anchors. -/
theorem PolarChart.orders {U C H : Set ℝ} {K L : Kernel}
    (chart : PolarChart U C H K L) (hU : IsOpen U)
    (hH : H ∈ 𝓝 (0 : ℝ)) (hconn : IsPreconnected H)
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    (hdiag : ∀ c ∈ C, K (c,c) = L (c,c))
    (hnK : ∀ c ∈ C, velocity K c = 0) (hnL : ∀ c ∈ C, velocity L c = 0) :
    (EqOn (ampDiff K L) 0 (C ×ˢ H) ∨
      ∃ e, FirstJet (ampDiff K L) C e ∧ 2 ≤ e ∧ Even e) ∧
    (EqOn (angleSum K L) 0 (C ×ˢ H) ∨
      ∃ r, FirstJet (angleSum K L) C r ∧ 3 ≤ r ∧ Odd r) ∧
    (EqOn (angleDiff K L) 0 (C ×ˢ H) ∨
      ∃ s, FirstJet (angleDiff K L) C s ∧ 3 ≤ s ∧ Odd s) := by
  have h0 := mem_of_mem_nhds hH
  obtain ⟨_, hA, hP, hM⟩ := chart.analytic hK hL
  have hCU (c : ℝ) (hc : c ∈ C) : c ∈ U := by
    have hd := (chart.domain (c,0) ⟨hc,h0⟩).1
    simpa [endpoints] using hd
  have href (c : ℝ) (hc : c ∈ C) : ∀ᶠ h in 𝓝 (0 : ℝ),
      (ampDiff K L (c,-h) = ampDiff K L (c,h)) ∧
      (angleSum K L (c,-h) = -angleSum K L (c,h)) ∧
      (angleDiff K L (c,-h) = -angleDiff K L (c,h)) := by
    filter_upwards [hH] with h hh
    obtain ⟨hx,hy⟩ := chart.domain (c,h) ⟨hc,hh⟩
    obtain ⟨pk,pl⟩ := chart.positive (c,h) ⟨hc,hh⟩
    obtain ⟨hk₁,hk₂⟩ := polar_reflect hK hx hy pk
    obtain ⟨hl₁,hl₂⟩ := polar_reflect hL hx hy pl
    simp only [ampDiff, angleSum, angleDiff, hk₁, hk₂, hl₁, hl₂]
    exact ⟨trivial, by ring, by ring⟩
  have first_angle (c : ℝ) (hc : c ∈ C) :
      jet (angleSum K L) 1 (c,0) = 0 ∧ jet (angleDiff K L) 1 (c,0) = 0 := by
    have d := chart.domain (c,0) ⟨hc,h0⟩
    obtain ⟨pk,pl⟩ := chart.positive (c,0) ⟨hc,h0⟩
    have hka := (polar_analytic (hK.analytic _ d) pk).2
    have hla := (polar_analytic (hL.analytic _ d) pl).2
    have hk' := normalized_first_angle hU hK (hCU c hc) (hnK c hc)
    have hl' := normalized_first_angle hU hL (hCU c hc) (hnL c hc)
    have hk : fderiv ℝ (angle K) (c,0) (0,1) = 0 := hk'
    have hl : fderiv ℝ (angle L) (c,0) (0,1) = 0 := hl'
    constructor
    · change fderiv ℝ (fun z => angle K z + angle L z) (c,0) (0,1) = 0
      simp [fderiv_fun_add hka.differentiableAt hla.differentiableAt, hk, hl]
    · change fderiv ℝ (fun z => angle K z - angle L z) (c,0) (0,1) = 0
      simp [fderiv_fun_sub hka.differentiableAt hla.differentiableAt, hk, hl]
  have phase {F : ℝ × ℝ → ℝ} (hF : AnalyticOnNhd ℝ F (C ×ˢ H))
      (hr : ∀ c ∈ C, ∀ᶠ h in 𝓝 (0:ℝ), F (c,-h) = - F (c,h))
      (h1 : ∀ c ∈ C, jet F 1 (c,0) = 0) :
      EqOn F 0 (C ×ˢ H) ∨ ∃ n, FirstJet F C n ∧ 3 ≤ n ∧ Odd n := by
    rcases firstJet_or_zero hconn h0 hF with flat | ⟨n, hn⟩
    · exact Or.inl flat
    obtain ⟨c,hc,hnc⟩ := hn.attained
    have hs : (fun h : ℝ => F (c,-h)) =ᶠ[𝓝 0] (fun h => (-1:ℝ) * F (c,h)) := by
      filter_upwards [hr c hc] with h hh
      simpa only [neg_one_mul] using hh
    have hodd : Odd n := (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1:ℝ) ≠ 1)).mp
      (coefficient_parity (hF (c,0) ⟨hc,h0⟩) hs hnc)
    have hne : n ≠ 1 := fun he => hnc (he ▸ h1 c hc)
    obtain ⟨k,hk⟩ := hodd
    exact Or.inr ⟨n,hn,by omega,⟨k,hk⟩⟩
  refine ⟨?_,phase hP (fun c hc => (href c hc).mono (fun _ h => h.2.1))
    (fun c hc => (first_angle c hc).1),phase hM (fun c hc => (href c hc).mono (fun _ h => h.2.2))
    (fun c hc => (first_angle c hc).2)⟩
  rcases firstJet_or_zero hconn h0 hA with flat | ⟨n, hn⟩
  · exact Or.inl flat
  obtain ⟨c,hc,hnc⟩ := hn.attained
  have hs : (fun h : ℝ => ampDiff K L (c,-h)) =ᶠ[𝓝 0]
      (fun h => (1:ℝ) * ampDiff K L (c,h)) := by
    filter_upwards [href c hc] with h hh
    simpa only [one_mul] using hh.1
  have hev : Even n := (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ) ≠ 1)).mp
    (coefficient_parity (hA (c,0) ⟨hc,h0⟩) hs hnc)
  have hz : ampDiff K L (c,0) = 0 := by
    unfold ampDiff
    rw [(polar_diagonal hK (hCU c hc)).1, (polar_diagonal hL (hCU c hc)).1, hdiag c hc, sub_self]
  have hne : n ≠ 0 := by rintro rfl; exact hnc hz
  obtain ⟨k,hk⟩ := hev
  exact Or.inr ⟨n,hn,by omega,⟨k,hk⟩⟩

end GapLaw

namespace GapLaw
open Transverse

private theorem flat_lower {C H : Set ℝ} {F : ℝ × ℝ → ℝ} (hH : H ∈ 𝓝 (0:ℝ))
    (hF : AnalyticOnNhd ℝ F (C ×ˢ H)) (hz : EqOn F 0 (C ×ˢ H))
    (n : ℕ) (a : ℝ) (ha : a ∈ C) : jet F n (a,0) = 0 := by
  have he : (fun h : ℝ => F (a,h)) =ᶠ[𝓝 0] (0 : ℝ → ℝ) := by
    filter_upwards [hH] with h hh
    exact hz ⟨ha,hh⟩
  rw [jet_eq (hF _ ⟨ha,mem_of_mem_nhds hH⟩), he.iteratedDeriv_eq n, iteratedDeriv_const_zero]

/-- Elimination of every finite normal order, including the cases in which
one or two of the three fields vanish identically. A flat field may be divided
by an arbitrarily high power when testing a non-flat competitor. -/
theorem PolarChart.flat_of_comparison {U C H : Set ℝ} {K L : Kernel}
    (chart : PolarChart U C H K L) (hU : IsOpen U)
    (hC : IsOpen C) (hCc : IsPreconnected C)
    (hH : IsOpen H) (h0 : (0:ℝ) ∈ H) (hHc : H.OrdConnected)
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    (hdiag : ∀ c ∈ C, K (c,c) = L (c,c))
    (hnK : ∀ c ∈ C, velocity K c = 0) (hnL : ∀ c ∈ C, velocity L c = 0)
    (hmagnitude : ∀ a ∈ C, ∀ {e r s : ℕ} (M : PolarModel K L a e r s),
      Even e → 0 < e → 0 < r → 0 < s → e+2 < r+s+3 → M.magnitude (a,0) = 0)
    (hphase : ∀ a ∈ C, ∀ {e r s : ℕ} (M : PolarModel K L a e r s),
      Odd r → Odd s → 3 ≤ r → 3 ≤ s → 0 < e → r+s+3 < e+2 →
      M.plus (a,0) * M.minus (a,0) = 0) :
    EqOn (ampDiff K L) 0 (C ×ˢ H) ∧
      (EqOn (angleSum K L) 0 (C ×ˢ H) ∨ EqOn (angleDiff K L) 0 (C ×ˢ H)) := by
  let A := ampDiff K L
  let P := angleSum K L
  let M := angleDiff K L
  let Lower (F : ℝ × ℝ → ℝ) (n : ℕ) := ∀ k < n, ∀ c ∈ C, jet F k (c,0) = 0
  obtain ⟨_,hAa,hPa,hMa⟩ := chart.analytic hK hL
  obtain ⟨ad,pd,md⟩ := chart.orders hU (hH.mem_nhds h0) hHc.isPreconnected hK hL hdiag hnK hnL
  have pad {F : ℝ × ℝ → ℝ} (ha : AnalyticOnNhd ℝ F (C ×ˢ H))
      (hz : EqOn F 0 (C ×ˢ H)) (n : ℕ) : Lower F n :=
    fun k _ c hc => flat_lower (hH.mem_nhds h0) ha hz k c hc
  have base {F : ℝ × ℝ → ℝ} (ha : AnalyticOnNhd ℝ F (C ×ˢ H))
      (hd : EqOn F 0 (C ×ˢ H) ∨ ∃ r, FirstJet F C r ∧ 3 ≤ r ∧ Odd r) : Lower F 3 := by
    rcases hd with hz | ⟨r,hr,h3,_⟩
    · exact pad ha hz 3
    · exact fun k hk => hr.lower k (lt_of_lt_of_le hk h3)
  have badA {e r s : ℕ} (j : FirstJet A C e) (ev : Even e)
      (he : 0 < e) (hr : 0 < r) (hs : 0 < s) (pr : Lower P r) (ms : Lower M s)
      (hcmp : e+2 < r+s+3) : False := by
    obtain ⟨a,ha,hv⟩ := j.attained
    obtain ⟨m⟩ := exists_polar_model hC hH hHc ha h0 chart hK hL he hr hs j.lower pr ms
    have hz := hmagnitude a ha m ev he hr hs hcmp
    rw [m.magnitude_coeff,div_eq_zero_iff] at hz
    exact hv (hz.resolve_right (by positivity))
  have badP {e r s : ℕ} (p : FirstJet P C r) (m : FirstJet M C s)
      (hro : Odd r) (hso : Odd s) (hr : 3 ≤ r) (hs : 3 ≤ s) (he : 0 < e)
      (ea : Lower A e) (hcmp : r+s+3 < e+2) : False := by
    have an {F : ℝ × ℝ → ℝ} (ha : AnalyticOnNhd ℝ F (C ×ˢ H)) (j : ℕ) :
        AnalyticOnNhd ℝ (fun a : ℝ => jet F j (a,0)) C :=
      fun a hc => coefficient_analytic (ha _ ⟨hc,h0⟩) j
    obtain ⟨a,ha,hv⟩ := simultaneous_nonzero hC hCc (an hPa r) (an hMa s) p.attained m.attained
    obtain ⟨model⟩ := exists_polar_model hC hH hHc ha h0 chart hK hL he
      (by omega : 0 < r) (by omega : 0 < s) ea p.lower m.lower
    have hz := hphase a ha model hro hso hr hs he hcmp
    rw [model.plus_coeff,model.minus_coeff,div_mul_div_comm,div_eq_zero_iff] at hz
    exact hv (hz.resolve_right (by positivity))
  rcases ad with af | ⟨e,ej,e2,ev⟩
  · refine ⟨af,?_⟩
    rcases pd with pf | ⟨r,pj,r3,ro⟩
    · exact Or.inl pf
    rcases md with mf | ⟨s,mj,s3,so⟩
    · exact Or.inr mf
    exact (badP pj mj ro so r3 s3 (e := r+s+3) (by omega) (pad hAa af _) (by omega)).elim
  · exfalso
    rcases pd with pf | ⟨r,pj,r3,ro⟩
    · exact badA ej ev (by omega) (r := e+1) (s := 3) (by omega) (by decide)
        (pad hPa pf _) (base hMa md) (by omega)
    rcases md with mf | ⟨s,mj,s3,so⟩
    · exact badA ej ev (by omega) (r := r) (s := e+1) (by omega) (by omega)
        pj.lower (pad hMa mf _) (by omega)
    have hne : e+2 ≠ r+s+3 := by
      obtain ⟨i,hi⟩ := ev
      obtain ⟨j,hj⟩ := ro
      obtain ⟨k,hk⟩ := so
      omega
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact badA ej ev (by omega) (by omega) (by omega) pj.lower mj.lower lt
    · exact badP pj mj ro so r3 s3 (by omega) ej.lower gt

end GapLaw

namespace GapLaw
open scoped ComplexConjugate

/-- On a flat polar chart, the equality (or transposed equality) of the two
normalized kernels continues from a diagonal neighbourhood to the whole square. -/
theorem PolarChart.global_eq_of_flat {U C H : Set ℝ} {K L : Kernel} {a : ℝ}
    (chart : PolarChart U C H K L) (hU : IsPreconnected U)
    (ha : a ∈ U) (hC : C ∈ 𝓝 a) (hH : H ∈ 𝓝 (0 : ℝ))
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    (hm : EqOn (ampDiff K L) 0 (C ×ˢ H))
    (hp : EqOn (angleSum K L) 0 (C ×ˢ H) ∨ EqOn (angleDiff K L) 0 (C ×ˢ H)) :
    EqOn K L (U ×ˢ U) ∨ EqOn K (transpose L) (U ×ˢ U) := by
  let w (z : ℝ × ℝ) : ℝ × ℝ := ((z.1+z.2)/2,z.1-z.2)
  have hwa : w (a,a) = (a,0) := by dsimp [w]; congr 1 <;> ring
  have near : ∀ᶠ z in 𝓝 (a,a), w z ∈ C ×ˢ H := by
    have hw : ContinuousAt w (a,a) := by dsimp [w]; fun_prop
    exact hw.eventually (hwa ▸ prod_mem_nhds hC hH)
  have he (z : ℝ × ℝ) : endpoints (w z) = z := by ext <;> simp [w,endpoints] <;> ring
  have hs (z : ℝ × ℝ) : endpoints ((w z).1,-(w z).2) = (z.2,z.1) := by
    ext <;> simp [w,endpoints] <;> ring
  have mag (z : ℝ × ℝ) (hz : w z ∈ C ×ˢ H) : amplitude K (w z) = amplitude L (w z) :=
    sub_eq_zero.mp (hm hz)
  rcases hp with plus | minus
  · right
    have tran : AnalyticOnNhd ℝ (transpose L) (U ×ˢ U) :=
      fun z hz => (hL.analytic _ ⟨hz.2,hz.1⟩).comp (analyticAt_snd.prod analyticAt_fst)
    apply hK.analytic.eqOn_of_preconnected_of_eventuallyEq tran (hU.prod hU) (show (a,a) ∈ U ×ˢ U from ⟨ha,ha⟩)
    filter_upwards [near] with z hz
    have hp' : angle K (w z) = -angle L (w z) := eq_neg_of_add_eq_zero_left (plus hz)
    obtain ⟨hx,hy⟩ := chart.domain (w z) hz
    obtain ⟨hmag,hang⟩ := polar_reflect hL hx hy (chart.positive _ hz).2
    have hleft := polar_repr K (w z)
    have hright := polar_repr L ((w z).1,-(w z).2)
    rw [he] at hleft
    rw [hs,hmag,hang] at hright
    exact hleft.symm.trans (by simpa only [mag z hz,hp',transpose] using hright)
  · left
    apply hK.analytic.eqOn_of_preconnected_of_eventuallyEq hL.analytic (hU.prod hU) (show (a,a) ∈ U ×ˢ U from ⟨ha,ha⟩)
    filter_upwards [near] with z hz
    have hang : angle K (w z) = angle L (w z) := sub_eq_zero.mp (minus hz)
    have hleft := polar_repr K (w z)
    rw [mag z hz,hang,polar_repr,he] at hleft
    exact hleft.symm

private theorem phase_add (χ ψ : ℝ → ℝ) (x : ℝ) :
    phase (fun t => χ t + ψ t) x = phase χ x * phase ψ x := by
  simp [phase, mul_add, Complex.exp_add]

private theorem phase_neg (χ : ℝ → ℝ) (x : ℝ) :
    phase (fun t => -χ t) x = (phase χ x)⁻¹ := by
  simp [phase, Complex.exp_neg]

private theorem gauge_comp (χ ψ : ℝ → ℝ) (L : Kernel) (z : ℝ × ℝ) :
    gauge χ (gauge ψ L) z = gauge (fun t => χ t + ψ t) L z := by
  simp only [gauge, phase_add, mul_inv_rev]
  ring

private theorem gauge_undo (χ : ℝ → ℝ) (K : Kernel) (z : ℝ × ℝ) :
    gauge (fun x => -χ x) (gauge χ K) z = K z := by
  rw [gauge_comp]
  simp [gauge,phase]

private theorem transpose_gauge (χ : ℝ → ℝ) (L : Kernel) :
    transpose (gauge χ L) = gauge (fun t => -χ t) (transpose L) := by
  funext z
  simp only [transpose,gauge,phase_neg,inv_inv]
  ring

/-- Undo the two independently constructed phase normalizations. -/
theorem equivalent_of_normalized_eq {U : Set ℝ} {K L : Kernel} {χ ψ : ℝ → ℝ}
    (hχ : AnalyticOnNhd ℝ χ U) (hψ : AnalyticOnNhd ℝ ψ U)
    (he : EqOn (gauge χ K) (gauge ψ L) (U ×ˢ U) ∨
      EqOn (gauge χ K) (transpose (gauge ψ L)) (U ×ˢ U)) : EquivalentOn U K L := by
  have undo {φ : ℝ → ℝ} {T : Kernel} (hz : EqOn (gauge χ K) (gauge φ T) (U ×ˢ U)) :
      EqOn K (gauge (fun x => -χ x + φ x) T) (U ×ˢ U) := by
    intro z h
    have hv := congrArg (fun v : ℂ => phase (fun x => -χ x) z.1 *
      (phase (fun x => -χ x) z.2)⁻¹ * v) (hz h)
    change gauge (fun x => -χ x) (gauge χ K) z = gauge (fun x => -χ x) (gauge φ T) z at hv
    rwa [gauge_undo,gauge_comp] at hv
  rcases he with direct | transposed
  · exact ⟨_,hχ.neg.add hψ,Or.inl (undo direct)⟩
  · rw [transpose_gauge] at transposed
    exact ⟨_,hχ.neg.add hψ.neg,Or.inr (undo transposed)⟩

/-- Independently gauge-transforming the two competitors preserves every
one-sided short-interval observation, at the same nonzero coupling. -/
theorem ShortData.gauges {U : Set ℝ} {K L : Kernel} {κ : ℝ} (he : ShortData U K L κ)
    {χ ψ : ℝ → ℝ} (hχ : AnalyticOnNhd ℝ χ U) (hψ : AnalyticOnNhd ℝ ψ U) :
    ShortData U (gauge χ K) (gauge ψ L) κ := by
  have k : EquivalentOn U (gauge χ K) K := ⟨χ,hχ,Or.inl (fun _ _ => rfl)⟩
  have l : EquivalentOn U (gauge ψ L) L := ⟨ψ,hψ,Or.inl (fun _ _ => rfl)⟩
  intro a ha
  obtain ⟨δ,hδ,h⟩ := he a ha
  refine ⟨δ,hδ,?_⟩
  intro t ht hδt
  obtain ⟨sub,eq⟩ := h t ht hδt
  exact ⟨sub,(k.det_eq measurableSet_Icc sub κ).trans (eq.trans (l.det_eq measurableSet_Icc sub κ).symm)⟩

end GapLaw

namespace GapLaw

/-- Assembly for the two strict leading-order comparisons. The comparison
hypothesis is discharged by the integrated second and third cycle limits. -/
theorem ShortData.equivalent_of_comparison {U : Set ℝ} {K L : Kernel} {κ : ℝ}
    (he : ShortData U K L κ) (hκ : κ ≠ 0) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    (compare : ∀ {X Y : Kernel}, AnalyticHermitian U X → AnalyticHermitian U Y →
      ShortData U X Y κ → (∀ a ∈ U, X (a,a) = Y (a,a)) → ∀ a ∈ U,
      ∀ {e r s : ℕ} (M : PolarModel X Y a e r s),
      (Even e → 0 < e → 0 < r → 0 < s → e+2 < r+s+3 → M.magnitude (a,0) = 0) ∧
      (Odd r → Odd s → 3 ≤ r → 3 ≤ s → 0 < e → r+s+3 < e+2 →
        M.plus (a,0) * M.minus (a,0) = 0)) : EquivalentOn U K L := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact ⟨fun _ => 0,fun _ _ => analyticAt_const,Or.inl (by simp)⟩
  obtain ⟨χ,hχ,hX,vX⟩ := exists_normalized_gauge hU hconn.ordConnected hK
  obtain ⟨ψ,hψ,hY,vY⟩ := exists_normalized_gauge hU hconn.ordConnected hL
  have hxy := he.gauges hχ hψ
  have diag : ∀ a ∈ U, gauge χ K (a,a) = gauge ψ L (a,a) :=
    fun _ ha => hxy.diagonal_eq hκ hU hX.analytic hY.analytic ha
  obtain ⟨b,hb,chart⟩ := exists_polar_chart hU hX hY ha
  have h0 : (0:ℝ) ∈ ball 0 b := mem_ball_self hb
  have sub : ball a b ⊆ U := by
    intro c hc
    simpa [endpoints] using (chart.domain (c,0) ⟨hc,h0⟩).1
  have hcmp := @compare _ _ hX hY hxy diag
  obtain ⟨amp,angles⟩ := chart.flat_of_comparison hU isOpen_ball
    (convex_ball a b).isPreconnected isOpen_ball h0 (convex_ball (0:ℝ) b).isPreconnected.ordConnected
    hX hY (fun c hc => diag c (sub hc)) (fun c hc => vX c (sub hc)) (fun c hc => vY c (sub hc))
    (fun c hc _ _ _ m => (hcmp c (sub hc) m).1) (fun c hc _ _ _ m => (hcmp c (sub hc) m).2)
  exact equivalent_of_normalized_eq hχ hψ (chart.global_eq_of_flat hconn ha
    (ball_mem_nhds _ hb) (ball_mem_nhds _ hb) hX hY amp angles)

end GapLaw
