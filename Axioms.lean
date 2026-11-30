/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw

/-! Axiom check for the declarations in the README results table. Run with `lake env lean Axioms.lean`. -/

-- Theorem 1 (interval identifiability)
#print axioms GapLaw.shortData_iff_equivalent
#print axioms GapLaw.shortData_iff_open_windows
#print axioms GapLaw.EquivalentOn.det_eq_of_nullMeasurable
#print axioms GapLaw.restrictedDet_realized_of_nullMeasurable

-- Corollary 2 (identifiability of the law)
#print axioms GapLaw.law_eq_of_short_observations

-- Section 1, equality of all principal minors
#print axioms GapLaw.equivalent_iff_all_minors

-- Lemma 3 (mixed triangle integral)
#print axioms GapLaw.IntegralKernel.Triangle.mixedIntegral_pos

-- Corollary 4 (a differential test)
#print axioms GapLaw.equivalent_iff_differentialTest
#print axioms GapLaw.shortData_iff_differentialTest

-- Proposition 5 (a smooth counterexample)
#print axioms GapLaw.SmoothExample.smooth_kernel
#print axioms GapLaw.SmoothExample.kernel_positive
#print axioms GapLaw.SmoothExample.positive_contraction
#print axioms GapLaw.SmoothExample.short_det
#print axioms GapLaw.SmoothExample.det_difference
#print axioms GapLaw.SmoothExample.long_det_ne
#print axioms GapLaw.SmoothExample.same_short_observations
#print axioms GapLaw.SmoothExample.concrete_laws
