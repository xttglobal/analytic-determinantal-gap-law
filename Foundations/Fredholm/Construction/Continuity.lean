/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Analytic

/-! # Joint and disk-uniform continuity of the Fredholm determinant

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The explicit bound on
bounded nuclear balls is uniform on bounded scalar disks. Scalar continuity
and the sharp perturbation bound give joint continuity in both variables.
-/
noncomputable section
namespace Foundations.Fredholm
open scoped Topology
open Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Nuclear-norm convergence gives uniform determinant convergence on every closed disk. -/
theorem tendstoUniformlyOn_fredholmDet_of_tendsto (u : ℕ → NuclearMap H H)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun n => fredholmDet (u n)) (fredholmDet A) atTop (Metric.closedBall 0 R) := by
  obtain ⟨M, hM, hbound⟩ := approximation_norm_bound u A hu
  let L := M + ‖A‖
  have huL (n : ℕ) : ‖u n‖ ≤ L := (hbound n).trans (le_add_of_nonneg_right (norm_nonneg A))
  have hAL : ‖A‖ ≤ L := le_add_of_nonneg_left hM.le
  let K := R * Real.exp (R * (2 * L))
  have hK : 0 ≤ K := mul_nonneg hR (Real.exp_pos _).le
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hs := (tendsto_iff_norm_sub_tendsto_zero.mp hu).eventually
    (gt_mem_nhds (by positivity : 0 < ε / (K + 1)))
  filter_upwards [hs] with n hn
  intro z hz
  have hz' : ‖z‖ ≤ R := by simpa using hz
  rw [dist_comm, dist_eq_norm]
  apply (fredholmDet_disk_ball_bound (u n) A R L hR (huL n) hAL z hz').trans_lt
  have he := (lt_div_iff₀ (by positivity : 0 < K + 1)).mp hn
  change K * ‖u n - A‖ < ε
  nlinarith [norm_nonneg (u n - A)]

/-- The Fredholm determinant is jointly continuous in the nuclear operator and scalar. -/
theorem continuous_fredholmDet :
    Continuous (fun p : NuclearMap H H × ℂ => fredholmDet p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨A, z⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hA : Tendsto (fun p : NuclearMap H H × ℂ => p.1) (𝓝 (A, z)) (𝓝 A) :=
    continuous_fst.tendsto _
  have hz : Tendsto (fun p : NuclearMap H H × ℂ => p.2) (𝓝 (A, z)) (𝓝 z) :=
    continuous_snd.tendsto _
  have hd := (hA.sub (tendsto_const_nhds (x := A))).norm
  have he := (Real.continuous_exp.tendsto _).comp
    (hz.norm.mul (hA.norm.add (tendsto_const_nhds (x := ‖A‖))))
  have hfirst := (hz.norm.mul hd).mul he
  have hsecond := (((continuous_fredholmDet_scalar A).tendsto z).comp hz).sub
    (tendsto_const_nhds (x := fredholmDet A z))
  let g : NuclearMap H H × ℂ → ℝ := fun p =>
    ‖p.2‖ * ‖p.1 - A‖ * Real.exp (‖p.2‖ * (‖p.1‖ + ‖A‖)) +
      ‖fredholmDet A p.2 - fredholmDet A z‖
  have hg : Tendsto g (𝓝 (A, z)) (𝓝 0) := by
    simpa only [g, Function.comp_apply, sub_self, norm_zero, mul_zero, zero_mul, zero_add]
      using hfirst.add hsecond.norm
  have hb (p : NuclearMap H H × ℂ) :
      ‖fredholmDet p.1 p.2 - fredholmDet A z‖ ≤ g p := by
    calc
      _ ≤ ‖fredholmDet p.1 p.2 - fredholmDet A p.2‖ +
          ‖fredholmDet A p.2 - fredholmDet A z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ g p := add_le_add (fredholmDet_perturbation_bound_sharp p.1 A p.2) le_rfl
  exact squeeze_zero (fun p => norm_nonneg _) hb hg

end Foundations.Fredholm
