/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Approximation

/-! # Approximation-independent Fredholm determinant

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. A finite-rank nuclear
approximation defines the complex limit. The sharp estimate compares any
two approximations directly, proving independence and uniform convergence
on every closed disk without common ranges or a common presentation.
-/
noncomputable section
namespace Foundations.Fredholm
open scoped Topology
open Filter Set FiniteDeterminant HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A finite-rank approximation supplied by the nuclear-norm density theorem. -/
def approximation (A : NuclearMap H H) : ℕ → NuclearMap H H :=
  A.exists_finiteRank_approximation.choose

theorem approximation_finite (A : NuclearMap H H) (n : ℕ) :
    IsFiniteRank (approximation A n).toContinuousLinearMap :=
  A.exists_finiteRank_approximation.choose_spec.1 n

theorem approximation_tendsto (A : NuclearMap H H) :
    Tendsto (approximation A) atTop (𝓝 A) :=
  A.exists_finiteRank_approximation.choose_spec.2

/-- The Fredholm determinant is the complex limit of finite-range determinants. -/
def fredholmDet (A : NuclearMap H H) (z : ℂ) : ℂ :=
  limUnder atTop (fun n => finiteValue (approximation A n) (approximation_finite A n) z)

theorem approximation_tendsto_fredholmDet (A : NuclearMap H H) (z : ℂ) :
    Tendsto (fun n => finiteValue (approximation A n) (approximation_finite A n) z) atTop
      (𝓝 (fredholmDet A z)) :=
  (finiteRank_cauchySeq _ _ A (approximation_tendsto A) z).tendsto_limUnder

/-- Independent approximations to the same operator have determinant difference tending to zero. -/
theorem finiteRank_difference_tendsto_zero (u v : ℕ → NuclearMap H H)
    (huF : ∀ n, IsFiniteRank (u n).toContinuousLinearMap)
    (hvF : ∀ n, IsFiniteRank (v n).toContinuousLinearMap)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) (hv : Tendsto v atTop (𝓝 A)) (z : ℂ) :
    Tendsto (fun n => finiteValue (u n) (huF n) z - finiteValue (v n) (hvF n) z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => Directional.finiteDet_perturbation_bound_nuclearNorm (u n) (v n) (huF n) (hvF n) z)
  have hnorm := (hu.sub hv).norm
  have hexp := (Real.continuous_exp.tendsto _).comp ((hu.norm.add hv.norm).const_mul ‖z‖)
  simpa using ((tendsto_const_nhds (x := ‖z‖)).mul hnorm).mul hexp

/-- Every finite-rank approximation in the nuclear norm converges to the same determinant. -/
theorem finiteRank_tendsto_fredholmDet (u : ℕ → NuclearMap H H)
    (huF : ∀ n, IsFiniteRank (u n).toContinuousLinearMap)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) (z : ℂ) :
    Tendsto (fun n => finiteValue (u n) (huF n) z) atTop (𝓝 (fredholmDet A z)) := by
  have hd := finiteRank_difference_tendsto_zero u (approximation A) huF (approximation_finite A)
    A hu (approximation_tendsto A) z
  simpa using hd.add (approximation_tendsto_fredholmDet A z)

/-- The approximation-independent convergence is uniform on every finite closed disk. -/
theorem finiteRank_tendstoUniformlyOn_fredholmDet (u : ℕ → NuclearMap H H)
    (huF : ∀ n, IsFiniteRank (u n).toContinuousLinearMap)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun n z => finiteValue (u n) (huF n) z) (fredholmDet A) atTop
      (Metric.closedBall 0 R) :=
  (finiteRank_uniformCauchySeqOn u huF A hu R hR).tendstoUniformlyOn_of_tendsto
    (fun z _ => finiteRank_tendsto_fredholmDet u huF A hu z)

/-- The constant sequence identifies the finite-rank determinant with the limit. -/
theorem fredholmDet_finiteRank (A : NuclearMap H H)
    (hA : IsFiniteRank A.toContinuousLinearMap) (z : ℂ) :
    fredholmDet A z = finiteValue A hA z := by
  exact tendsto_nhds_unique
    (finiteRank_tendsto_fredholmDet (fun _ => A) (fun _ => hA) A tendsto_const_nhds z)
    tendsto_const_nhds

@[simp] theorem fredholmDet_zero (z : ℂ) : fredholmDet (0 : NuclearMap H H) z = 1 := by
  calc
    _ = finiteValue (0 : NuclearMap H H) finiteRank_zero z :=
      fredholmDet_finiteRank (0 : NuclearMap H H) finiteRank_zero z
    _ = 1 := finiteDet_zero z

@[simp] theorem fredholmDet_at_zero (A : NuclearMap H H) : fredholmDet A 0 = 1 := by
  have h := approximation_tendsto_fredholmDet A 0
  simp only [finiteValue, finiteDet_at_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end Foundations.Fredholm
