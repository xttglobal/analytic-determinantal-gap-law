/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Directional.Gauges
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! # Real affine paths and their nuclear gauge

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Restriction of the complex
Fréchet derivative gives the real path derivative. Convexity is applied to
the point on the segment before bounding its nuclear gauge.
-/
noncomputable section
namespace Foundations.FiniteDeterminant.Directional
open scoped Topology
open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real affine path has the compressed complex directional derivative. -/
theorem compressionDet_real_hasDerivAt (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (z : ℂ) (B D : H →L[ℂ] H) (x : ℝ) :
    HasDerivAt (fun t : ℝ => compressionDet S (B + (t : ℂ) • D) z)
      (compressedDirection S z (B + (x : ℂ) • D) D) x := by
  have h := compressionDet_hasDerivAt S z (B + (x : ℂ) • D) D
  have hg : HasDerivAt (fun t : ℂ => t - (x : ℂ)) 1 (x : ℂ) :=
    (hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)
  have hc := h.comp_of_eq (x : ℂ) hg (by simp)
  have he (t : ℂ) : B + (x : ℂ) • D + (t - (x : ℂ)) • D = B + t • D := by
    rw [sub_smul]
    abel
  simp only [mul_one] at hc
  simpa only [Function.comp_apply, he] using hc.comp_ofReal

/-- The affine segment and its convex combination are the same operator. -/
theorem affine_eq_convex (A B : H →L[ℂ] H) (t : ℝ) :
    B + (t : ℂ) • (A - B) = ((1 - t : ℝ) : ℂ) • B + (t : ℂ) • A := by
  simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, smul_sub]
  abel

/-- The nuclear gauge at a segment point obeys the convex mass bound. -/
theorem nuclearGauge_affine_le (A B : H →L[ℂ] H) (hA : IsNuclear A) (hB : IsNuclear B)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    nuclearGauge (B + (t : ℂ) • (A - B)) ≤ nuclearGauge A + nuclearGauge B := by
  rw [affine_eq_convex]
  have h := nuclearGauge_add_le (hB.smul ((1 - t : ℝ) : ℂ)) (hA.smul (t : ℂ))
  rw [nuclearGauge_smul hB, nuclearGauge_smul hA] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  apply h.trans
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (nuclearGauge_nonneg hA),
    mul_nonneg ht.1 (nuclearGauge_nonneg hB)]

end Foundations.FiniteDeterminant.Directional
