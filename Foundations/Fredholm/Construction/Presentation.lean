/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Limit
import Foundations.Fredholm.Construction.FiniteAlgebra

/-! # Exact presenting matrices and scalar compatibility of the Fredholm limit

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Nuclear prefixes
have the coefficient matrices `φ_i(v_j)`. Their operator identity transports
uniform convergence to the same approximation-independent determinant.
-/
noncomputable section
namespace Foundations.Fredholm
open scoped Topology
open Filter FiniteDeterminant HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every presenting series converges to the same operator determinant in its exact matrix form. -/
theorem presentation_tendstoUniformlyOn_fredholmDet (p : NuclearSeries H H)
    (A : NuclearMap H H) (hp : p.operator = A.toContinuousLinearMap) (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun N z => Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ) +
      z • Matrix.of (fun i j : Fin N => p.functional i (p.vector j)))) (fredholmDet A) atTop
      (Metric.closedBall 0 R) := by
  have ht : Tendsto p.truncateNuclearMap atTop (𝓝 A) := by
    convert p.truncateNuclearMap_tendsto using 1
    exact congrArg (fun T : NuclearMap H H => 𝓝 T) (NuclearMap.ext hp).symm
  have h := finiteRank_tendstoUniformlyOn_fredholmDet p.truncateNuclearMap
    (p.finiteDimensional_range_truncate) A ht R hR
  simpa only [finiteValue, NuclearSeries.truncateNuclearMap, finiteDet_truncate] using h

/-- Scalar multiplication of the nuclear operator scales the determinant parameter. -/
theorem fredholmDet_smul (A : NuclearMap H H) (c z : ℂ) :
    fredholmDet (c • A) z = fredholmDet A (z * c) := by
  have h := finiteRank_tendsto_fredholmDet (fun n => c • approximation A n)
    (fun n => finiteRank_smul (approximation_finite A n) c) (c • A)
    ((approximation_tendsto A).const_smul c) z
  have h' := h.congr' (Eventually.of_forall fun n =>
    finiteValue_smul (approximation A n) (approximation_finite A n) c z)
  exact tendsto_nhds_unique h' (approximation_tendsto_fredholmDet A (z * c))

end Foundations.Fredholm
