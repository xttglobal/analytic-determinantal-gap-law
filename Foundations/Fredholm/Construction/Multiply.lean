/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Construction.FiniteMultiply

/-! # Multiplicativity of the infinite Fredholm determinant

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. Independent finite-rank
approximations and the mixed ideal estimate transport finite multiplicativity.
-/
noncomputable section
open scoped Topology
open Filter
namespace Foundations.Fredholm
open HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Multiplicativity for arbitrary nuclear operators, with no commutation hypothesis. -/
theorem fredholmDet_multiplicative (A B : NuclearMap H H) :
    fredholmDet (A + B + product A B) 1 = fredholmDet A 1 * fredholmDet B 1 := by
  let u := approximation A
  let v := approximation B
  have hu : Tendsto u atTop (𝓝 A) := approximation_tendsto A
  have hv : Tendsto v atTop (𝓝 B) := approximation_tendsto B
  have hfin (n : ℕ) : IsFiniteRank (u n + v n + product (u n) (v n)).toContinuousLinearMap :=
    finiteRank_add (finiteRank_add (approximation_finite A n) (approximation_finite B n))
      (finiteRank_product (u n) (v n) (approximation_finite A n))
  have hl := finiteRank_tendsto_fredholmDet (fun n => u n + v n + product (u n) (v n)) hfin
    (A + B + product A B) ((hu.add hv).add (product_tendsto u v A B hu hv)) 1
  have hr := (approximation_tendsto_fredholmDet A 1).mul (approximation_tendsto_fredholmDet B 1)
  apply tendsto_nhds_unique hl
  exact hr.congr' (Eventually.of_forall fun n =>
    (finiteValue_multiplicative (u n) (v n) (approximation_finite A n) (approximation_finite B n)).symm)

/-- Scalar multiplicativity retains the ordered product `AB`. -/
theorem fredholmDet_multiplicative_scalar (A B : NuclearMap H H) (z : ℂ) :
    fredholmDet (A + B + z • product A B) z = fredholmDet A z * fredholmDet B z := by
  have h := fredholmDet_multiplicative (z • A) (z • B)
  have he : z • A + z • B + product (z • A) (z • B) =
      z • (A + B + z • product A B) := by
    apply NuclearMap.ext
    ext x
    simp [ContinuousLinearMap.comp_apply, smul_add, smul_smul]
  rw [he, fredholmDet_smul, fredholmDet_smul, fredholmDet_smul] at h
  simpa using h

end Foundations.Fredholm
