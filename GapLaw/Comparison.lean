/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.LeadingCycles

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace GapLaw

private theorem scaled_limit {f : ℝ → ℝ} (hf : ContinuousAt f 0) (m d : ℕ) (hle : d ≤ m) :
    Tendsto (fun t : ℝ => t^m*f t/t^d) (𝓝[Ioi 0] 0) (𝓝 (if m=d then f 0 else 0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[Ioi 0] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (ht.pow (m-d)).mul (hf.tendsto.mono_left nhdsWithin_le_nhds)
  have hh : (0:ℝ)^(m-d)*f 0 = if m=d then f 0 else 0 := by
    split_ifs with he
    · simp [he]
    · simp [Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle (Ne.symm he))]
  rw [hh] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htn : t ≠ 0 := ne_of_gt (show 0 < t from ht)
  conv_rhs => rw [show m = (m-d)+d by omega, pow_add]
  field_simp

private theorem sum_single_limit (f : ℕ → ℝ → ℝ) (j d : ℕ) (hj : j < d) (b : ℝ)
    (h : ∀ n, Tendsto (fun t : ℝ => f n t / t^d) (𝓝[Ioi 0] 0) (𝓝 (if n=j then b else 0))) :
    Tendsto (fun t : ℝ => (∑ n ∈ Finset.range d, f n t) / t^d) (𝓝[Ioi 0] 0) (𝓝 b) := by
  have hh := tendsto_finsetSum (Finset.range d) (fun n _ => h n)
  simpa only [← Finset.sum_div,Finset.sum_ite_eq',Finset.mem_range.mpr hj,if_true] using hh

namespace PolarModel
variable {K L : Kernel} {a : ℝ} {e r s : ℕ} (M : PolarModel K L a e r s)

private theorem zero_limit {U : Set ℝ} (hU : IsOpen U) (ha : a ∈ U)
    (hd : ∀ x ∈ U, K (x,x) = L (x,x)) (κ : ℝ) (d : ℕ) :
    Tendsto (fun t : ℝ => ((cycleTerm K a t κ 0).re-(cycleTerm L a t κ 0).re)/t^d) (𝓝[Ioi 0] 0) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (zero_cycle_difference hU ha hd κ)] with t he
  simp [he]

private theorem pair_limit {U : Set ℝ} (hU : IsOpen U) (ha : a ∈ U)
    (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L) (κ : ℝ) (d : ℕ) (hle : d ≤ e+2) :
    Tendsto (fun t : ℝ => ((cycleTerm K a t κ 1).re-(cycleTerm L a t κ 1).re)/t^d)
      (𝓝[Ioi 0] 0) (𝓝 (if e+2=d then cycleWeight κ 1 * M.pairIntegral 0 else 0)) := by
  have h := (scaled_limit M.pairIntegral_continuous.continuousAt (e+2) d hle).const_mul (cycleWeight κ 1)
  rw [mul_ite,mul_zero] at h
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (M.pair_term hU hK hL ha κ)] with t he
  rw [he]
  ring

private theorem higher_limit (hK : AnalyticAt ℝ K (a,a)) (hL : AnalyticAt ℝ L (a,a))
    (κ : ℝ) (d n : ℕ) (hE : d < e+(n+1)) (hP : d ≤ r+s+(n+1)) :
    Tendsto (fun t : ℝ => ((cycleTerm K a t κ n).re-(cycleTerm L a t κ n).re)/t^d) (𝓝[Ioi 0] 0)
      (𝓝 (if r+s+(n+1)=d then cycleWeight κ n * M.angleIntegral n 0 else 0)) := by
  have h := ((scaled_limit (M.magIntegral_continuous n).continuousAt _ d hE.le).add
    (scaled_limit (M.angleIntegral_continuous n).continuousAt _ d hP)).const_mul (cycleWeight κ n)
  rw [if_neg (Ne.symm hE.ne),zero_add,mul_ite,mul_zero] at h
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (M.term_difference hK hL κ n)] with t he
  rw [he]
  ring

/-- The first discrepancy of the real parts would occur in the two-cycle at e+2. -/
theorem exclude_magnitude {U : Set ℝ} {κ : ℝ} (heq : ShortData U K L κ)
    (hU : IsOpen U) (ha : a ∈ U) (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    (hκ : κ ≠ 0) (hd : ∀ x ∈ U, K (x,x) = L (x,x)) (hle : e+2 < r+s+3)
    (he : Even e) (he₀ : 0 < e) : M.magnitude (a,0) = 0 := by
  let d := e+2
  let b := cycleWeight κ 1 * M.pairIntegral 0
  have hlim := sum_single_limit (fun n t => (cycleTerm K a t κ n).re - (cycleTerm L a t κ n).re)
    1 d (by dsimp [d]; omega) b (by
      intro n
      rcases n with _ | n
      · simpa using zero_limit hU ha hd κ d
      rcases n with _ | n
      · simpa [d,b] using M.pair_limit hU ha hK hL κ d (by rfl)
      · have h' := M.higher_limit (hK.analytic _ ⟨ha,ha⟩) (hL.analytic _ ⟨ha,ha⟩) κ d (n+2)
          (by dsimp [d]; omega) (by dsimp [d]; omega)
        simpa only [if_neg (show r+s+(n+2+1) ≠ d by dsimp [d]; omega),
          if_neg (show n+2 ≠ 1 by omega)] using h')
  have hz := tendsto_nhds_unique hlim (heq.finite_cycle_eq hU hK.analytic hL.analytic ha d)
  change cycleWeight κ 1 * M.pairIntegral 0 = 0 at hz
  rw [M.pairIntegral_zero he₀] at hz
  have hw : cycleWeight κ 1 ≠ 0 := by unfold cycleWeight; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hκ)) (by norm_num)
  exact ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hw)).resolve_right (squareMoment_pos he).ne')).resolve_left
    (mul_ne_zero (by norm_num) (M.base_pos hL ha).ne'))

/-- The first discrepancy of the real parts would occur in the three-cycle at
r+s+3. The integral of the two independent odd triangle phases is positive. -/
theorem exclude_phase {U : Set ℝ} {κ : ℝ} (heq : ShortData U K L κ)
    (hU : IsOpen U) (ha : a ∈ U) (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    (hκ : κ ≠ 0) (hd : ∀ x ∈ U, K (x,x) = L (x,x)) (hle : r+s+3 < e+2)
    (hr : Odd r) (hs : Odd s) (hr₃ : 3 ≤ r) (hs₃ : 3 ≤ s) : M.plus (a,0)*M.minus (a,0) = 0 := by
  let d := r+s+3
  let b := cycleWeight κ 2 * M.angleIntegral 2 0
  have hlim := sum_single_limit (fun n t => (cycleTerm K a t κ n).re - (cycleTerm L a t κ n).re)
    2 d (by dsimp [d]; omega) b (by
      intro n
      rcases n with _ | n
      · simpa using zero_limit hU ha hd κ d
      rcases n with _ | n
      · simpa only [if_neg (show e+2 ≠ d by dsimp [d]; omega),if_neg (show 1 ≠ (2:ℕ) by decide)] using M.pair_limit hU ha hK hL κ d hle.le
      rcases n with _ | n
      · simpa [d,b] using M.higher_limit (hK.analytic _ ⟨ha,ha⟩) (hL.analytic _ ⟨ha,ha⟩) κ d 2
          (by dsimp [d]; omega) (by rfl)
      · have h' := M.higher_limit (hK.analytic _ ⟨ha,ha⟩) (hL.analytic _ ⟨ha,ha⟩) κ d (n+3)
          (by dsimp [d]; omega) (by dsimp [d]; omega)
        simpa only [if_neg (show r+s+(n+3+1) ≠ d by dsimp [d]; omega),
          if_neg (show n+3 ≠ 2 by omega)] using h')
  have hz := tendsto_nhds_unique hlim (heq.finite_cycle_eq hU hK.analytic hL.analytic ha d)
  change cycleWeight κ 2 * M.angleIntegral 2 0 = 0 at hz
  rw [M.angleIntegral_triangle (by omega) (by omega)] at hz
  have hw : cycleWeight κ 2 ≠ 0 := by unfold cycleWeight; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hκ)) (by norm_num)
  have h' := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hw)).resolve_right (triangleMoment_pos hr hs hr₃ hs₃).ne'
  rw [mul_assoc (-(1/2:ℝ)*M.base (a,0)^3)] at h'
  exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (M.base_pos hL ha).ne'))

end PolarModel
end GapLaw
