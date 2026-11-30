/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Directional
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Uniform Cauchy estimates for finite determinants

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. The sharp finite
nuclear-norm perturbation estimate gives a uniform Cauchy bound on every
closed complex disk for every finite-rank nuclear approximation.
-/
noncomputable section
namespace Foundations.Fredholm
open scoped Topology
open Filter Set FiniteDeterminant HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite-range determinant, on a nuclear-map input. -/
def finiteValue (A : NuclearMap H H) (hA : IsFiniteRank A.toContinuousLinearMap) (z : ℂ) : ℂ :=
  finiteDet A.toContinuousLinearMap hA z

/-- The sharp finite estimate is uniform on every closed disk, including radius zero. -/
theorem finiteValue_disk_bound (A B : NuclearMap H H)
    (hA : IsFiniteRank A.toContinuousLinearMap) (hB : IsFiniteRank B.toContinuousLinearMap)
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖finiteValue A hA z - finiteValue B hB z‖ ≤
      R * ‖A - B‖ * Real.exp (R * (‖A‖ + ‖B‖)) := by
  apply (Directional.finiteDet_perturbation_bound_nuclearNorm A B hA hB z).trans
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (by positivity))
  · exact (Real.exp_pos _).le
  · positivity

/-- A common nuclear norm bound gives a common Lipschitz constant on the disk. -/
theorem finiteValue_ball_bound (A B : NuclearMap H H)
    (hA : IsFiniteRank A.toContinuousLinearMap) (hB : IsFiniteRank B.toContinuousLinearMap)
    (R M : ℝ) (hR : 0 ≤ R) (hAM : ‖A‖ ≤ M) (hBM : ‖B‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖finiteValue A hA z - finiteValue B hB z‖ ≤
      (R * Real.exp (R * (2 * M))) * ‖A - B‖ := by
  apply (finiteValue_disk_bound A B hA hB R hR z hz).trans
  calc
    _ ≤ R * ‖A - B‖ * Real.exp (R * (2 * M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith) hR
    _ = _ := by ring

/-- Convergent nuclear approximants have a single finite positive norm bound. -/
theorem approximation_norm_bound (u : ℕ → NuclearMap H H) (A : NuclearMap H H)
    (hu : Tendsto u atTop (𝓝 A)) : ∃ M > 0, ∀ n, ‖u n‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_pos_norm_le
  exact ⟨M, hM, fun n => h (u n) ⟨n, rfl⟩⟩

/-- Every finite-rank approximation is uniformly Cauchy on each closed disk. -/
theorem finiteRank_uniformCauchySeqOn (u : ℕ → NuclearMap H H)
    (hfinite : ∀ n, IsFiniteRank (u n).toContinuousLinearMap)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) (R : ℝ) (hR : 0 ≤ R) :
    UniformCauchySeqOn (fun n z => finiteValue (u n) (hfinite n) z) atTop (Metric.closedBall 0 R) := by
  obtain ⟨M, hM, hbound⟩ := approximation_norm_bound u A hu
  let K := R * Real.exp (R * (2 * M))
  have hK : 0 ≤ K := mul_nonneg hR (Real.exp_pos _).le
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq (ε / (K + 1)) (by positivity)
  refine ⟨N, fun m hm n hn z hz => ?_⟩
  have hsmall := hN m hm n hn
  rw [dist_eq_norm] at hsmall ⊢
  have he := (lt_div_iff₀ (by positivity : 0 < K + 1)).mp hsmall
  have hz' : ‖z‖ ≤ R := by simpa using hz
  apply (finiteValue_ball_bound (u m) (u n) (hfinite m) (hfinite n)
    R M hR (hbound m) (hbound n) z hz').trans_lt
  change K * ‖u m - u n‖ < ε
  nlinarith [norm_nonneg (u m - u n)]

/-- In particular every scalar determinant sequence is Cauchy. -/
theorem finiteRank_cauchySeq (u : ℕ → NuclearMap H H)
    (hfinite : ∀ n, IsFiniteRank (u n).toContinuousLinearMap)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) (z : ℂ) :
    CauchySeq (fun n => finiteValue (u n) (hfinite n) z) := by
  have h := finiteRank_uniformCauchySeqOn u hfinite A hu ‖z‖ (norm_nonneg z)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp h ε hε
  exact ⟨N, fun m hm n hn => hN m hm n hn z (by simp)⟩

end Foundations.Fredholm
