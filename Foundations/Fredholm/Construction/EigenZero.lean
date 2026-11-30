/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.Cyclic

/-! # Vanishing at a negative unit eigenvector

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. A rank-one correction
makes every finite approximant retain the given eigenvector. Its
range determinant vanishes, and nuclear convergence gives the limit.
-/
noncomputable section
open scoped Topology
open Filter
namespace Foundations.Fredholm
open HilbertTrace FiniteDeterminant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A negative unit eigenvector forces the finite range determinant to vanish. -/
theorem finiteValue_eq_zero_of_eigenvector (A : NuclearMap H H)
    (hA : IsFiniteRank A.toContinuousLinearMap) (e : H) (he : e ≠ 0)
    (ha : A.toContinuousLinearMap e = -e) : finiteValue A hA 1 = 0 := by
  letI := hA
  let R := LinearMap.range A.toContinuousLinearMap.toLinearMap
  have heR : e ∈ R := ⟨-e, by simp [ha]⟩
  let v : R := ⟨e, heR⟩
  change LinearMap.det (LinearMap.id + (1 : ℂ) •
    A.toContinuousLinearMap.toLinearMap.rangeRestrict.domRestrict R) = 0
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hk
  have hv : v ∈ LinearMap.ker (LinearMap.id + (1 : ℂ) •
      A.toContinuousLinearMap.toLinearMap.rangeRestrict.domRestrict R) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    simpa [v, ha] using add_neg_cancel e
  rw [hk] at hv
  exact he (congrArg Subtype.val (show v = 0 from hv))

/-- A continuous functional taking value one on a nonzero Hilbert vector. -/
def eigenFunctional (e : H) : H →L[ℂ] ℂ := (inner ℂ e e)⁻¹ • innerSL ℂ e

theorem eigenFunctional_self (e : H) (he : e ≠ 0) : eigenFunctional e e = 1 := by
  change (inner ℂ e e)⁻¹ * inner ℂ e e = 1
  exact inv_mul_cancel₀ (inner_self_ne_zero.mpr he)

/-- The rank-one correction is nuclear-small and retains the eigenvector. -/
theorem fredholmDet_eq_zero_of_eigenvector (A : NuclearMap H H)
    (e : H) (he : e ≠ 0) (ha : A.toContinuousLinearMap e = -e) : fredholmDet A 1 = 0 := by
  let P : H →L[ℂ] H := (eigenFunctional e).smulRight e
  have hP : P e = e := by simp [P, eigenFunctional_self e he]
  let u := approximation A
  let v : ℕ → NuclearMap H H := fun n => u n + NuclearMap.precompose P (A - u n)
  have hc (n : ℕ) : IsFiniteRank (NuclearMap.precompose P (A - u n)).toContinuousLinearMap := by
    have hh : (NuclearMap.precompose P (A - u n)).toContinuousLinearMap =
        (eigenFunctional e).smulRight ((A - u n).toContinuousLinearMap e) := by
      ext x
      simp [P, ContinuousLinearMap.comp_apply, smul_sub]
    rw [hh]
    exact finiteRank_smulRight _ _
  have hfin (n : ℕ) : IsFiniteRank (v n).toContinuousLinearMap :=
    finiteRank_add (approximation_finite A n) (hc n)
  have hve (n : ℕ) : (v n).toContinuousLinearMap e = -e := by
    change (u n).toContinuousLinearMap e + (A - u n).toContinuousLinearMap (P e) = -e
    rw [hP]
    simp [ha]
  have hu : Tendsto u atTop (𝓝 A) := approximation_tendsto A
  have hc0 := (NuclearMap.precompose P).continuous.tendsto (A - A) |>.comp
    ((tendsto_const_nhds (x := A)).sub hu)
  have hv : Tendsto v atTop (𝓝 A) := by simpa [v] using hu.add hc0
  have hd := finiteRank_tendsto_fredholmDet v hfin A hv 1
  apply tendsto_nhds_unique hd
  convert (tendsto_const_nhds (x := (0 : ℂ))) using 1
  funext n
  exact finiteValue_eq_zero_of_eigenvector (v n) (hfin n) e he (hve n)

end Foundations.Fredholm
