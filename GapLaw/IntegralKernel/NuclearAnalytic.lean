/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.NuclearProduct
import Foundations.Fredholm.Construction.LogAnalytic
import Mathlib.Analysis.Analytic.Composition
noncomputable section
set_option autoImplicit false
open scoped Topology
namespace GapLaw.IntegralKernel.NuclearAnalytic
open Foundations Foundations.HilbertTrace Foundations.Fredholm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trace logarithm coefficients on the nuclear Banach space. -/
def logSeries : FormalMultilinearSeries ℂ (NuclearMap H H) ℂ
  | 0 => 0
  | n+1 => ((-1 : ℂ)^n/(n+1 : ℂ)) •
      trace.compContinuousMultilinearMap (NuclearProduct.orderedProduct n)

lemma logSeries_successor_diagonal (A : NuclearMap H H) (n : ℕ) :
    logSeries (n+1) (fun _ => A)=logTerm A n 1 := by
  simp [logSeries,logTerm,NuclearProduct.orderedProduct_diagonal]

lemma norm_logSeries_le (n : ℕ) : ‖logSeries (H:=H) n‖≤1 := by
  cases n with
  | zero => simp [logSeries]
  | succ n =>
    have hden : (1 : ℝ)≤‖(n+1 : ℂ)‖ := by
      rw [show (n+1 : ℂ)=((n+1 : ℕ) : ℂ) by push_cast; rfl,Complex.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hc : ‖(-1 : ℂ)^n/(n+1 : ℂ)‖≤1 := by
      simp only [norm_div,norm_pow,norm_neg,norm_one,one_pow]
      exact (div_le_self zero_le_one hden)
    have hp : ‖trace.compContinuousMultilinearMap
        (NuclearProduct.orderedProduct (H:=H) n)‖≤1 :=
      (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_one₀ norm_trace_le (norm_nonneg _)
          (NuclearProduct.norm_orderedProduct_le n))
    change ‖((-1 : ℂ)^n/(n+1 : ℂ)) •
      trace.compContinuousMultilinearMap (NuclearProduct.orderedProduct (H:=H) n)‖≤1
    rw [norm_smul]
    exact mul_le_one₀ hc (norm_nonneg _) hp

lemma one_le_logSeries_radius : (1 : ENNReal)≤(logSeries (H:=H)).radius := by
  simpa using (logSeries (H:=H)).le_radius_of_bound 1
    (r:= (1 : NNReal)) (fun n => by simpa using norm_logSeries_le (H:=H) n)

/-- Nuclear-norm control gives a power series for the normalized logarithm as a
function of the nuclear operator, on the unit ball. -/
theorem normalizedLog_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall (fun A : NuclearMap H H => normalizedLog A 1)
      logSeries 0 1 where
  r_le := one_le_logSeries_radius
  r_pos := zero_lt_one
  hasSum := by
    intro A hA
    have hn : ‖A‖<1 := by
      change A∈Metric.eball (0 : NuclearMap H H) (↑(1 : NNReal)) at hA
      rw [Metric.eball_coe] at hA
      simpa only [Metric.mem_ball,dist_zero_right,NNReal.coe_one] using hA
    have hop : ‖A.toContinuousLinearMap‖<1 :=
      (show ‖A.toContinuousLinearMap‖≤‖A‖ by
        simpa only [NuclearMap.norm_eq_nuclearGauge] using norm_le_nuclearGauge A.nuclear).trans_lt hn
    have hs := (summable_norm_logTerm A 1 (by simpa using hop)).of_norm.hasSum
    have ht : HasSum (fun n => logSeries (H:=H) (n+1) (fun _ => A))
        (normalizedLog A 1) := hs.congr_fun (fun n =>
      logSeries_successor_diagonal A n)
    simp only [zero_add]
    apply (hasSum_nat_add_iff' 1).mp
    simpa [logSeries] using ht

/-- The normalized logarithm is analytic in the operator at the zero operator. -/
theorem normalizedLog_analyticAt_zero :
    AnalyticAt ℂ (fun A : NuclearMap H H => normalizedLog A 1) 0 :=
  normalizedLog_hasFPowerSeriesOnBall.analyticAt

/-- Fredholm determinants depend analytically on the nuclear operator
near zero. -/
theorem fredholmDet_analyticAt_zero :
    AnalyticAt ℂ (fun A : NuclearMap H H => fredholmDet A 1) 0 := by
  have he : AnalyticAt ℂ (fun A : NuclearMap H H => Complex.exp (normalizedLog A 1)) 0 :=
    analyticAt_cexp.comp normalizedLog_analyticAt_zero
  apply he.congr
  filter_upwards [Metric.ball_mem_nhds (0 : NuclearMap H H) zero_lt_one] with A hA
  have hn : ‖A‖<1 := by simpa using hA
  have hop : ‖A.toContinuousLinearMap‖<1 :=
    (show ‖A.toContinuousLinearMap‖≤‖A‖ by
      simpa only [NuclearMap.norm_eq_nuclearGauge] using norm_le_nuclearGauge A.nuclear).trans_lt hn
  exact exp_normalizedLog_eq_fredholmDet A 1 (by simpa using hop)

end GapLaw.IntegralKernel.NuclearAnalytic
