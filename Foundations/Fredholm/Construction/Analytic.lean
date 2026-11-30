/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Presentation
import Foundations.Fredholm.Construction.Bounds
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Entireness and derivative convergence of the Fredholm determinant

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Uniform convergence on
closed disks gives locally uniform convergence on the whole plane. The
holomorphic locally uniform limit theorem supplies differentiability of
the limit and locally uniform convergence of its scalar derivatives.
-/
noncomputable section
namespace Foundations.Fredholm
open scoped Topology
open Filter Set HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every finite-rank approximation converges locally uniformly on the whole plane. -/
theorem finiteRank_tendstoLocallyUniformlyOn_fredholmDet (u : ℕ → NuclearMap H H)
    (huF : ∀ n, IsFiniteRank (u n).toContinuousLinearMap)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) :
    TendstoLocallyUniformlyOn (fun n z => finiteValue (u n) (huF n) z) (fredholmDet A) atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_le
  apply (finiteRank_tendstoUniformlyOn_fredholmDet u huF A hu R hR.le).mono
  intro z hz
  simpa using hbound z hz

/-- Entireness follows from locally uniform convergence of the finite polynomials. -/
theorem fredholmDet_differentiable (A : NuclearMap H H) : Differentiable ℂ (fredholmDet A) := by
  rw [← differentiableOn_univ]
  apply (finiteRank_tendstoLocallyUniformlyOn_fredholmDet (approximation A)
    (approximation_finite A) A (approximation_tendsto A)).differentiableOn _ isOpen_univ
  exact Eventually.of_forall fun n => (finiteValue_differentiable _ (approximation_finite A n)).differentiableOn

/-- Scalar derivatives of every finite approximation converge locally uniformly to the derivative. -/
theorem finiteRank_deriv_tendstoLocallyUniformlyOn (u : ℕ → NuclearMap H H)
    (huF : ∀ n, IsFiniteRank (u n).toContinuousLinearMap)
    (A : NuclearMap H H) (hu : Tendsto u atTop (𝓝 A)) :
    TendstoLocallyUniformlyOn (fun n => deriv (finiteValue (u n) (huF n))) (deriv (fredholmDet A))
      atTop univ := by
  exact (finiteRank_tendstoLocallyUniformlyOn_fredholmDet u huF A hu).deriv
    (Eventually.of_forall fun n => (finiteValue_differentiable _ (huF n)).differentiableOn) isOpen_univ

/-- Scalar continuity of the infinite determinant. -/
theorem continuous_fredholmDet_scalar (A : NuclearMap H H) : Continuous (fredholmDet A) :=
  (fredholmDet_differentiable A).continuous

end Foundations.Fredholm
