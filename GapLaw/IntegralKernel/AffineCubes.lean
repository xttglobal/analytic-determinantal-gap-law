/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace GapLaw.IntegralKernel.AffineCubes

/-- Finite product measures scale by the product of their finite
nonnegative scalar factors, including the empty product. -/
lemma pi_smul {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i))
    [∀ i, IsFiniteMeasure (μ i)] (c : NNReal) :
    Measure.pi (fun i => (c : ENNReal) • μ i)=
      ((c : ENNReal)^Fintype.card ι) • Measure.pi μ := by
  letI (i : ι) : IsFiniteMeasure ((c : ENNReal) • μ i) := by
    change IsFiniteMeasure (c • μ i)
    infer_instance
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply,Measure.pi_pi,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ]

theorem map_affine_volume (a t : ℝ) (ht : t≠0) :
    volume.map (fun x : ℝ => a+t*x)=ENNReal.ofReal |t⁻¹| • volume := by
  calc
    _ = (volume.map (fun x : ℝ => t*x)).map (fun x => a+x) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [Real.map_volume_mul_left ht,Measure.map_smul,map_add_left_eq_self]

lemma preimage_interval (a t : ℝ) (ht : 0<t) :
    (fun x : ℝ => a+t*x) ⁻¹' Set.Icc a (a+t)=Set.Icc 0 1 := by
  ext x
  simp only [Set.mem_preimage,Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1,h.2]

/-- The pushforward of the unit-interval Lebesgue measure, with its
positive Jacobian factor, is the moving-interval measure. -/
theorem map_unit_interval (a t : ℝ) (ht : 0<t) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun x => a+t*x)=
      ENNReal.ofReal t⁻¹ • volume.restrict (Set.Icc a (a+t)) := by
  have h := Measure.restrict_map (μ:=volume) (f:=fun x : ℝ => a+t*x)
    (by fun_prop) (measurableSet_Icc : MeasurableSet (Set.Icc a (a+t)))
  rw [preimage_interval a t ht,map_affine_volume a t ht.ne',Measure.restrict_smul,
    abs_of_pos (inv_pos.mpr ht)] at h
  exact h.symm

/-- Affine pushforward on finite Lebesgue cubes, including dimension zero. -/
theorem map_unit_cube (a t : ℝ) (ht : 0<t) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1))).map
      (fun x : Fin n → ℝ => fun i => a+t*x i)=
      (ENNReal.ofReal t⁻¹)^n •
        Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc a (a+t))) := by
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (fun x : ℝ => a+t*x)).aemeasurable)]
  simp_rw [map_unit_interval a t ht]
  let c : NNReal := ⟨t⁻¹,(inv_pos.mpr ht).le⟩
  have hc : (c : ENNReal)=ENNReal.ofReal t⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have h := pi_smul (fun _ : Fin n => volume.restrict (Set.Icc a (a+t))) c
  rw [hc,Fintype.card_fin] at h
  exact h


end GapLaw.IntegralKernel.AffineCubes
