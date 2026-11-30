/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.AffineIntegrals
import GapLaw.IntegralKernel.KernelMinors
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped Topology
namespace GapLaw.IntegralKernel.AffineFredholm
open Foundations Foundations.Fredholm

/-- Any realization of a compact analytic kernel has the full
minor series; operator uniqueness removes the existential choice of realization. -/
theorem series_for_realization (f : ℝ × ℝ → ℂ) (I : Set ℝ)
    (hI : IsCompact I) (hf : ∀ z∈I ×ˢ I, AnalyticAt ℝ f z)
    (A : NuclearMap (Lp ℂ 2 (volume.restrict I)) (Lp ℂ 2 (volume.restrict I)))
    (hA : KernelAssembly.Realizes (μ:=volume.restrict I) (fun x y => f (x,y)) A) :
    (∀ n : ℕ, Integrable (MinorLimits.kernelMinor (ι:=Fin n) (fun x y => f (x,y)))
      (Measure.pi (fun _ : Fin n => volume.restrict I))) ∧
    ∀ z : ℂ, HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)*
      (∫ x : Fin n → ℝ, MinorLimits.kernelMinor (fun x y => f (x,y)) x
        ∂Measure.pi (fun _ : Fin n => volume.restrict I))) (fredholmDet A z) := by
  obtain ⟨C,hC,hi,hs⟩ := KernelMinors.compact_lebesgue_minor_series f I hI hf
  have hAC : A=C := KernelUniqueness.unique _ A C hA hC
  subst C
  have hm (n : ℕ) : (Measure.pi (fun _ : Fin n => volume.restrict I))=
      volume.restrict (Set.univ.pi (fun _ : Fin n => I)) := by
    rw [volume_pi,Measure.restrict_pi_pi]
  constructor
  · intro n
    change Integrable (fun x : Fin n → ℝ => Matrix.det
      (Matrix.of (fun a b : Fin n => f (x a,x b))))
      (Measure.pi (fun _ : Fin n => volume.restrict I))
    rw [hm n]
    exact hi n
  · intro z
    change HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)*
      (∫ x : Fin n → ℝ, Matrix.det (Matrix.of (fun a b : Fin n => f (x a,x b)))
        ∂Measure.pi (fun _ : Fin n => volume.restrict I))) (fredholmDet A z)
    simp_rw [hm]
    exact hs z

/-- Fredholm determinants on a positively oriented moving interval
agree with the Jacobian-scaled unit-interval determinant. -/
theorem fredholm_affine (f : ℝ × ℝ → ℂ) (a t : ℝ) (ht : 0<t)
    (hf : ∀ z∈Set.Icc a (a+t) ×ˢ Set.Icc a (a+t), AnalyticAt ℝ f z)
    (A : NuclearMap (Lp ℂ 2 (volume.restrict (Set.Icc a (a+t))))
      (Lp ℂ 2 (volume.restrict (Set.Icc a (a+t)))))
    (hA : KernelAssembly.Realizes (μ:=volume.restrict (Set.Icc a (a+t)))
      (fun x y => f (x,y)) A)
    (B : NuclearMap (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))))
    (hB : KernelAssembly.Realizes (μ:=volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun x y => f (a+t*x,a+t*y)) B) (z : ℂ) :
    fredholmDet A z=fredholmDet B (z*(t:ℂ)) := by
  let g : ℝ × ℝ → ℂ := fun w => f (a+t*w.1,a+t*w.2)
  have hg : ∀ w∈Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ g w := by
    intro w hw
    have hx : a+t*w.1∈Set.Icc a (a+t) := by
      constructor <;> nlinarith [hw.1.1,hw.1.2]
    have hy : a+t*w.2∈Set.Icc a (a+t) := by
      constructor <;> nlinarith [hw.2.1,hw.2.2]
    have hm1 : AnalyticAt ℝ (fun v : ℝ × ℝ => a+t*v.1) w :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_fst)
    have hm2 : AnalyticAt ℝ (fun v : ℝ × ℝ => a+t*v.2) w :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_snd)
    have hm : AnalyticAt ℝ (fun v : ℝ × ℝ => (a+t*v.1,a+t*v.2)) w := hm1.prod hm2
    exact (hf _ ⟨hx,hy⟩).comp (f:=fun v : ℝ × ℝ => (a+t*v.1,a+t*v.2)) hm
  obtain ⟨hiA,hsA⟩ := series_for_realization f _ isCompact_Icc hf A hA
  obtain ⟨_,hsB⟩ := series_for_realization g _ isCompact_Icc hg B hB
  have hc (n : ℕ) :
      (∫ x : Fin n → ℝ, MinorLimits.kernelMinor (fun x y => f (x,y)) x
        ∂Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc a (a+t))))=
      (t:ℂ)^n*(∫ x : Fin n → ℝ, MinorLimits.kernelMinor (fun x y => g (x,y)) x
        ∂Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    AffineIntegrals.integral_change a t ht n _ (hiA n).aestronglyMeasurable
  apply (hsA z).unique
  apply (hsB (z*(t:ℂ))).congr_fun
  intro n
  rw [hc,mul_pow]
  ring

end GapLaw.IntegralKernel.AffineFredholm
