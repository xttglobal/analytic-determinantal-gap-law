/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Fredholm.Directional.FixedSpace

/-! # Directional evaluation on a fixed orthogonal compression

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapter 3. The base and direction are
compressed into the same finite subspace. Bounded composition gives
joint continuity, and the affine path has its directional derivative.
-/
noncomputable section
namespace Foundations.FiniteDeterminant.Directional
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite orthogonal compression of the bounded operator. -/
def compress (S : Submodule ℂ H) [FiniteDimensional ℂ S] (A : H →L[ℂ] H) : S →L[ℂ] S :=
  S.orthogonalProjectionOnto.comp (A.comp S.subtypeL)

theorem compress_add_smul (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A D : H →L[ℂ] H) (t : ℂ) :
    compress S (A + t • D) = compress S A + t • compress S D := by
  ext x
  simp [compress]

/-- Directional evaluation on the common compression. -/
def compressedDirection (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (z : ℂ) (A D : H →L[ℂ] H) : ℂ :=
  ambientDirection z (compress S A) (compress S D)

theorem continuous_compress (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    Continuous (compress S : (H →L[ℂ] H) → S →L[ℂ] S) := by
  unfold compress
  fun_prop

/-- Both operator variables can vary simultaneously in the fixed-space derivative. -/
theorem compressedDirection_continuous (S : Submodule ℂ H) [FiniteDimensional ℂ S] (z : ℂ) :
    Continuous (fun p : (H →L[ℂ] H) × (H →L[ℂ] H) => compressedDirection S z p.1 p.2) := by
  exact (compressionDet_direction_continuous z).comp
    (((continuous_compress S).comp continuous_fst).prodMk
      ((continuous_compress S).comp continuous_snd))

/-- Differentiation of the finite compression determinant. -/
theorem compressionDet_hasDerivAt (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (z : ℂ) (A D : H →L[ℂ] H) :
    HasDerivAt (fun t : ℂ => compressionDet S (A + t • D) z)
      (compressedDirection S z A D) 0 := by
  change HasDerivAt (fun t : ℂ => ambientDet z (compress S (A + t • D)))
    (ambientDirection z (compress S A) (compress S D)) 0
  simp_rw [compress_add_smul]
  exact ambientDet_hasDerivAt z (compress S A) (compress S D)

end Foundations.FiniteDeterminant.Directional
