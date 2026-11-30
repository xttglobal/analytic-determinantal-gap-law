/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Analytic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Foundations.Trace.Continuous

/-! # The Fredholm derivative at zero is the Hilbert trace

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The linear coefficient
of the finite compression determinant is its trace. Locally uniform
derivative convergence and nuclear trace continuity give the infinite result.
-/
noncomputable section
open scoped Topology
open Filter
namespace Foundations.Fredholm
open HilbertTrace FiniteDeterminant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite determinant has the finite-range trace as its derivative at zero. -/
theorem finiteValue_hasDerivAt_zero (A : NuclearMap H H)
    (hA : IsFiniteRank A.toContinuousLinearMap) :
    HasDerivAt (finiteValue A hA) (trace A) 0 := by
  letI := hA
  let R := LinearMap.range A.toContinuousLinearMap.toLinearMap
  let L := A.toContinuousLinearMap.toLinearMap.rangeRestrict.domRestrict R
  let b := Module.finBasis ℂ R
  let M : Matrix (Fin (Module.finrank ℂ R)) (Fin (Module.finrank ℂ R)) ℂ := LinearMap.toMatrix b b L
  let p : Polynomial ℂ := Matrix.det ((1 : Matrix (Fin (Module.finrank ℂ R)) (Fin (Module.finrank ℂ R)) (Polynomial ℂ)) + (Polynomial.X : Polynomial ℂ) • M.map (Polynomial.C : ℂ →+* Polynomial ℂ))
  have hp (z : ℂ) : p.eval z = finiteValue A hA z := by
    change (Matrix.det ((1 : Matrix (Fin (Module.finrank ℂ R)) (Fin (Module.finrank ℂ R)) (Polynomial ℂ)) + (Polynomial.X : Polynomial ℂ) • M.map (Polynomial.C : ℂ →+* Polynomial ℂ))).eval z = _
    rw [eval_det, matPolyEquiv_eval_eq_map]
    change _ = LinearMap.det (LinearMap.id + z • L)
    rw [← LinearMap.det_toMatrix b]
    simp only [map_add, map_smul, LinearMap.toMatrix_id]
    congr 1
    ext i j
    change Polynomial.eval z ((if i = j then 1 else 0) +
        (Polynomial.X : Polynomial ℂ) * Polynomial.C (M i j)) =
      (if i = j then 1 else 0) + z * M i j
    by_cases hij : i = j <;> simp only [hij, if_true, if_false, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_X, Polynomial.eval_C]
  have ht : p.derivative.eval 0 = trace A := by
    rw [trace_finiteRank A hA]
    change (Polynomial.derivative (Matrix.det ((1 : Matrix (Fin (Module.finrank ℂ R)) (Fin (Module.finrank ℂ R)) (Polynomial ℂ)) + (Polynomial.X : Polynomial ℂ) • M.map (Polynomial.C : ℂ →+* Polynomial ℂ)))).eval 0 =
      LinearMap.trace ℂ R L
    rw [Matrix.derivative_det_one_add_X_smul, LinearMap.trace_eq_matrix_trace ℂ b]
  have h := p.hasDerivAt 0
  rw [ht] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => (hp z).symm)

/-- Every nuclear determinant has the continuous Hilbert trace as its derivative at zero. -/
theorem fredholmDet_hasDerivAt_zero (A : NuclearMap H H) :
    HasDerivAt (fredholmDet A) (trace A) 0 := by
  have hd := (finiteRank_deriv_tendstoLocallyUniformlyOn (approximation A)
    (approximation_finite A) A (approximation_tendsto A)).tendsto_at (Set.mem_univ (0 : ℂ))
  have ht := (trace.continuous.tendsto A).comp (approximation_tendsto A)
  have he : deriv (fredholmDet A) 0 = trace A := by
    apply tendsto_nhds_unique hd
    exact ht.congr' (Eventually.of_forall fun n =>
      (finiteValue_hasDerivAt_zero (approximation A n) (approximation_finite A n)).deriv.symm)
  rw [← he]
  exact (fredholmDet_differentiable A 0).hasDerivAt

end Foundations.Fredholm
