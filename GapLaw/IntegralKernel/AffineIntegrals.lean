/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.AffineCubes
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace GapLaw.IntegralKernel.AffineIntegrals

/-- Affine change of variables on restricted Lebesgue cubes.
The dimension-zero cube and complex-valued integrands are included. -/
theorem integral_change (a t : ℝ) (ht : 0<t) (n : ℕ)
    (F : (Fin n → ℝ) → ℂ)
    (hF : AEStronglyMeasurable F
      (Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc a (a+t))))) :
    (∫ x, F x ∂Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc a (a+t))))=
      (t : ℂ)^n*(∫ u, F (fun i => a+t*u i)
        ∂Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hm := AffineCubes.map_unit_cube a t ht n
  have hFm : AEStronglyMeasurable F
      ((Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1))).map
        (fun x : Fin n → ℝ => fun i => a+t*x i)) := by
    rw [hm]
    exact hF.smul_measure _
  have h := integral_map ((by fun_prop : Measurable
      (fun x : Fin n → ℝ => fun i => a+t*x i)
       ).aemeasurable) hFm
  rw [hm,integral_smul_measure] at h
  simp only [ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
    Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_inv] at h
  have hc : (t : ℂ)≠0 := by exact_mod_cast ht.ne'
  calc
    _ = ((t : ℂ)^n*((t : ℂ)⁻¹)^n)*
        (∫ x, F x ∂Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc a (a+t)))) := by
      rw [← mul_pow,mul_inv_cancel₀ hc,one_pow,one_mul]
    _ = _ := by rw [mul_assoc,h]

end GapLaw.IntegralKernel.AffineIntegrals
