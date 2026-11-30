/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Nuclear.Operations
import Mathlib.Algebra.Module.TransferInstance

/-! The gauge norm on a wrapper of nuclear
bounded operators. Only algebraic structures are transported from the nuclear
submodule. A fresh norm core defines the topology and the bounded-operator
inclusion is proved continuous. -/

namespace Foundations
noncomputable section
variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

structure NuclearMap where
  toContinuousLinearMap : E →L[ℂ] F
  nuclear : IsNuclear toContinuousLinearMap

namespace NuclearMap
variable {E F}

omit [CompleteSpace F] in
@[ext] theorem ext {T U : NuclearMap E F}
    (h : T.toContinuousLinearMap = U.toContinuousLinearMap) : T = U := by
  cases T
  cases U
  congr

private def equivSubmodule : NuclearMap E F ≃ nuclearSubmodule (E := E) (F := F) where
  toFun T := ⟨T.toContinuousLinearMap, T.nuclear⟩
  invFun T := ⟨T.val, T.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (NuclearMap E F) := equivSubmodule.addCommGroup
instance : Module ℂ (NuclearMap E F) := equivSubmodule.module ℂ

@[simp] theorem toContinuousLinearMap_zero :
    (0 : NuclearMap E F).toContinuousLinearMap = 0 := rfl
@[simp] theorem toContinuousLinearMap_add (T U : NuclearMap E F) :
    (T + U).toContinuousLinearMap = T.toContinuousLinearMap + U.toContinuousLinearMap := rfl
@[simp] theorem toContinuousLinearMap_neg (T : NuclearMap E F) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap := rfl
@[simp] theorem toContinuousLinearMap_sub (T U : NuclearMap E F) :
    (T - U).toContinuousLinearMap = T.toContinuousLinearMap - U.toContinuousLinearMap := rfl
@[simp] theorem toContinuousLinearMap_smul (a : ℂ) (T : NuclearMap E F) :
    (a • T).toContinuousLinearMap = a • T.toContinuousLinearMap := rfl

instance : Norm (NuclearMap E F) := ⟨fun T => nuclearGauge T.toContinuousLinearMap⟩

omit [CompleteSpace F] in
@[simp] theorem norm_eq_nuclearGauge (T : NuclearMap E F) :
    ‖T‖ = nuclearGauge T.toContinuousLinearMap := rfl

private theorem normCore : NormedSpace.Core ℂ (NuclearMap E F) where
  norm_nonneg T := nuclearGauge_nonneg T.nuclear
  norm_smul a T := nuclearGauge_smul T.nuclear a
  norm_triangle T U := nuclearGauge_add_le T.nuclear U.nuclear
  norm_eq_zero_iff T := by
    rw [norm_eq_nuclearGauge, nuclearGauge_eq_zero_iff T.nuclear]
    exact ⟨fun h => ext h, fun h => by rw [h]; rfl⟩

instance : NormedAddCommGroup (NuclearMap E F) := .ofCore normCore
instance : NormedSpace ℂ (NuclearMap E F) := .ofCore normCore

def toOperator : NuclearMap E F →L[ℂ] (E →L[ℂ] F) :=
  LinearMap.mkContinuous
    { toFun := toContinuousLinearMap
      map_add' := toContinuousLinearMap_add
      map_smul' := toContinuousLinearMap_smul }
    1 (fun T => by simpa using norm_le_nuclearGauge T.nuclear)

@[simp] theorem toOperator_apply (T : NuclearMap E F) :
    toOperator T = T.toContinuousLinearMap := rfl

theorem toOperator_injective : Function.Injective (toOperator (E := E) (F := F)) :=
  fun _ _ h => ext h

theorem norm_toOperator_le : ‖toOperator (E := E) (F := F)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa using norm_le_nuclearGauge T.nuclear

@[simp] theorem toContinuousLinearMap_sum {ι : Type*} (s : Finset ι) (u : ι → NuclearMap E F) :
    (∑ i ∈ s, u i).toContinuousLinearMap = ∑ i ∈ s, (u i).toContinuousLinearMap :=
  map_sum toOperator u s

end NuclearMap
end
end Foundations
