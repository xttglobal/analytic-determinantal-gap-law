/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Trace.FiniteRank

/-! # Continuous trace on nuclear Hilbert operators

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. The finite-range trace extends by gauge-norm density, using
its dimension-independent bound.
-/
noncomputable section
open scoped Topology InnerProductSpace BigOperators
open Filter
namespace Foundations.HilbertTrace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite-dimensional ranges define the dense nuclear submodule. -/
def finiteRankSubmodule : Submodule ℂ (NuclearMap H H) where
  carrier := {T | IsFiniteRank T.toContinuousLinearMap}
  zero_mem' := finiteRank_zero
  add_mem' := fun hT hU => finiteRank_add hT hU
  smul_mem' := fun a _ hT => finiteRank_smul hT a

theorem mem_finiteRankSubmodule (T : NuclearMap H H) :
    T ∈ finiteRankSubmodule ↔ IsFiniteRank T.toContinuousLinearMap := Iff.rfl

def finiteTraceLinear : (finiteRankSubmodule (H := H)) →ₗ[ℂ] ℂ where
  toFun T := finiteTrace T.val.toContinuousLinearMap T.property
  map_add' T U := finiteTrace_add _ _ T.property U.property
  map_smul' a T := finiteTrace_smul _ T.property a

theorem finiteTraceLinear_apply (T : NuclearMap H H) (hT : T ∈ finiteRankSubmodule) :
    finiteTraceLinear ⟨T,hT⟩ = finiteTrace T.toContinuousLinearMap
      ((mem_finiteRankSubmodule T).mp hT) := rfl

theorem finiteTraceLinear_bound (T : finiteRankSubmodule (H := H)) :
    ‖finiteTraceLinear T‖ ≤ ‖(T : NuclearMap H H)‖ :=
  finiteTrace_norm_le_gauge _ T.property T.val.nuclear

theorem denseRange_finiteRank_subtype : DenseRange (finiteRankSubmodule (H := H)).subtype := by
  have he : Set.range (finiteRankSubmodule (H := H)).subtype =
      {T : NuclearMap H H | IsFiniteRank T.toContinuousLinearMap} := by
    ext T
    exact ⟨fun ⟨d,hd⟩ => hd ▸ d.property, fun h => ⟨⟨T,h⟩,rfl⟩⟩
  rw [DenseRange,he]
  exact NuclearMap.dense_finiteRank

/-- Continuous complex-linear trace in the nuclear gauge norm. -/
def trace : NuclearMap H H →L[ℂ] ℂ :=
  (finiteTraceLinear (H := H)).extendOfNorm (finiteRankSubmodule (H := H)).subtype

theorem trace_finiteRank (T : NuclearMap H H) (hT : IsFiniteRank T.toContinuousLinearMap) :
    trace T = finiteTrace T.toContinuousLinearMap hT := by
  exact LinearMap.extendOfNorm_eq denseRange_finiteRank_subtype
    ⟨1,fun d => by simpa using finiteTraceLinear_bound d⟩ ⟨T,hT⟩

theorem trace_unique (L : NuclearMap H H →L[ℂ] ℂ)
    (hL : ∀ (T : NuclearMap H H) (hT : IsFiniteRank T.toContinuousLinearMap),
      L T = finiteTrace T.toContinuousLinearMap hT) : L = trace := by
  symm
  apply LinearMap.extendOfNorm_unique denseRange_finiteRank_subtype 1
    (fun d => by simpa using finiteTraceLinear_bound d)
  ext d
  exact hL d.val d.property

theorem norm_trace_le : ‖trace (H := H)‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le denseRange_finiteRank_subtype zero_le_one
    (fun d => by simpa using finiteTraceLinear_bound d)

theorem norm_trace_apply_le (T : NuclearMap H H) : ‖trace T‖ ≤ ‖T‖ :=
  (trace.le_opNorm T).trans (by simpa using (mul_le_mul_of_nonneg_right
    (norm_trace_le (H := H)) (norm_nonneg T)))

@[simp] theorem trace_zero : trace (0 : NuclearMap H H) = 0 := map_zero _
theorem trace_add (T U : NuclearMap H H) : trace (T + U) = trace T + trace U := map_add _ _ _
theorem trace_smul (a : ℂ) (T : NuclearMap H H) : trace (a • T) = a * trace T := map_smul _ _ _
theorem norm_trace_sub_le (T U : NuclearMap H H) : ‖trace T - trace U‖ ≤ ‖T-U‖ := by
  rw [← map_sub]
  exact norm_trace_apply_le _

theorem trace_nuclearRankOne (φ : H →L[ℂ] ℂ) (v : H) : trace (nuclearRankOne φ v) = φ v := by
  rw [trace_finiteRank _ (finiteRank_smulRight φ v)]
  exact finiteTrace_smulRight φ v

theorem trace_hilbertRankOne (u v : H) :
    trace (nuclearRankOne (innerSL ℂ u) v) = inner ℂ u v := trace_nuclearRankOne _ _

theorem trace_tendsto {α : Type*} {l : Filter α} {u : α → NuclearMap H H}
    {T : NuclearMap H H} (hu : Tendsto u l (𝓝 T)) :
    Tendsto (fun a => trace (u a)) l (𝓝 (trace T)) := trace.continuous.continuousAt.tendsto.comp hu

end Foundations.HilbertTrace
