/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Multiply
import Foundations.Fredholm.Construction.TraceDerivative
import Foundations.Fredholm.Construction.Resolvent

/-! # Scalar Jacobi identity from multiplicativity

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The resolvent
factorization gives an exact local determinant identity. Differentiation
uses the trace derivative at zero, including singular finite ranks.
-/
noncomputable section
namespace Foundations.Fredholm
open HilbertTrace Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A resolvent factorization gives the scalar determinant derivative. -/
theorem fredholmDet_hasDerivAt_of_resolvent (A C : NuclearMap H H) (z : ℂ)
    (hC : (1 + z • A.toContinuousLinearMap) * C.toContinuousLinearMap = A.toContinuousLinearMap) :
    HasDerivAt (fredholmDet A) (fredholmDet A z * trace C) z := by
  have hc : C + product (z • A) C = A := by
    apply NuclearMap.ext
    change C.toContinuousLinearMap + (z • A.toContinuousLinearMap) * C.toContinuousLinearMap = _
    simpa [add_mul] using hC
  have hi (t : ℂ) : fredholmDet A (z + t) = fredholmDet A z * fredholmDet C t := by
    have he : z • A + t • C + product (z • A) (t • C) = (z + t) • A := by
      have hp : product (z • A) (t • C) = t • product (z • A) C :=
        map_smul (NuclearMap.postcompose (z • A).toContinuousLinearMap) t C
      rw [hp, add_assoc, ← smul_add, hc, ← add_smul]
    have h := fredholmDet_multiplicative (z • A) (t • C)
    rw [he, fredholmDet_smul, fredholmDet_smul, fredholmDet_smul] at h
    simpa using h
  have hl := (fredholmDet_differentiable A (z + 0)).hasDerivAt.comp 0 ((hasDerivAt_id (0 : ℂ)).const_add z)
  have hr := (fredholmDet_hasDerivAt_zero C).const_mul (fredholmDet A z)
  have hr' : HasDerivAt (fun t => fredholmDet A (z + t)) (fredholmDet A z * trace C) 0 :=
    hr.congr_of_eventuallyEq (Eventually.of_forall hi)
  have he : deriv (fredholmDet A) z = fredholmDet A z * trace C := by simpa using hl.unique hr'
  rw [← he]
  exact (fredholmDet_differentiable A z).hasDerivAt

/-- Jacobi identity on the full operator-norm disk. -/
theorem fredholmDet_hasDerivAt_resolvent (A : NuclearMap H H) (z : ℂ)
    (hz : ‖z‖ * ‖A.toContinuousLinearMap‖ < 1) :
    HasDerivAt (fredholmDet A) (fredholmDet A z * trace (nuclearResolvent A z)) z :=
  fredholmDet_hasDerivAt_of_resolvent A (nuclearResolvent A z) z (nuclearResolvent_equation A z hz)

end Foundations.Fredholm
