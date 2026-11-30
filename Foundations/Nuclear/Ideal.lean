/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Nuclear.Complete

/-! The nuclear Banach ideal and finite-rank density
in its gauge norm. Presentation composition gives the bounded ideal maps;
finite truncations and the nuclear gauge tail bound give density. These
are Banach-space results; the trace is defined in `Foundations.Trace`. -/

open scoped Topology
open Filter
namespace Foundations
noncomputable section
variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

namespace NuclearMap

def postcompose (B : F →L[ℂ] G) : NuclearMap E F →L[ℂ] NuclearMap E G :=
  LinearMap.mkContinuous
    { toFun T := ⟨B.comp T.toContinuousLinearMap, T.nuclear.postcompose B⟩
      map_add' T U := by ext; simp
      map_smul' a T := by ext; simp }
    ‖B‖ (fun T => nuclearGauge_postcompose_le T.nuclear B)

@[simp] theorem postcompose_apply (B : F →L[ℂ] G) (T : NuclearMap E F) :
    (postcompose B T).toContinuousLinearMap = B.comp T.toContinuousLinearMap := rfl

theorem norm_postcompose_le (B : F →L[ℂ] G) :
    ‖postcompose (E := E) B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro T
  exact nuclearGauge_postcompose_le T.nuclear B

def precompose (C : D →L[ℂ] E) : NuclearMap E F →L[ℂ] NuclearMap D F :=
  LinearMap.mkContinuous
    { toFun T := ⟨T.toContinuousLinearMap.comp C, T.nuclear.precompose C⟩
      map_add' T U := by ext; simp
      map_smul' a T := by ext; simp }
    ‖C‖ (fun T => by simpa [mul_comm] using nuclearGauge_precompose_le T.nuclear C)

@[simp] theorem precompose_apply (C : D →L[ℂ] E) (T : NuclearMap E F) :
    (precompose C T).toContinuousLinearMap = T.toContinuousLinearMap.comp C := rfl

theorem norm_precompose_le (C : D →L[ℂ] E) :
    ‖precompose (F := F) C‖ ≤ ‖C‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro T
  simpa [mul_comm] using nuclearGauge_precompose_le T.nuclear C

end NuclearMap

namespace NuclearSeries

theorem isNuclear_truncate (p : NuclearSeries E F) (N : ℕ) : IsNuclear (p.truncate N) := by
  have h := p.isNuclear_operator.sub (p.isNuclear_sub_truncate N)
  simpa using h

def truncateNuclearMap (p : NuclearSeries E F) (N : ℕ) : NuclearMap E F :=
  ⟨p.truncate N, p.isNuclear_truncate N⟩

theorem truncateNuclearMap_tendsto (p : NuclearSeries E F) :
    Tendsto p.truncateNuclearMap atTop (𝓝 (⟨p.operator, p.isNuclear_operator⟩ : NuclearMap E F)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  convert p.nuclearGauge_sub_truncate_tendsto using 1
  ext N
  rw [norm_sub_rev]
  rfl

end NuclearSeries

namespace NuclearMap

theorem exists_finiteRank_approximation (T : NuclearMap E F) :
    ∃ u : ℕ → NuclearMap E F,
      (∀ n, FiniteDimensional ℂ (LinearMap.range (u n).toContinuousLinearMap.toLinearMap)) ∧
      Tendsto u atTop (𝓝 T) := by
  obtain ⟨p, hp⟩ := T.nuclear
  refine ⟨p.truncateNuclearMap, fun n => p.finiteDimensional_range_truncate n, ?_⟩
  have heq : (⟨p.operator, p.isNuclear_operator⟩ : NuclearMap E F) = T := ext hp
  rw [← heq]
  exact p.truncateNuclearMap_tendsto

theorem dense_finiteRank : Dense {T : NuclearMap E F |
    FiniteDimensional ℂ (LinearMap.range T.toContinuousLinearMap.toLinearMap)} := by
  intro T
  obtain ⟨u, hu, hlim⟩ := exists_finiteRank_approximation T
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hu)

end NuclearMap
end
end Foundations
