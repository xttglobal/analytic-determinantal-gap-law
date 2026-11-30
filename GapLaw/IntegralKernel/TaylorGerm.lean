/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

/-! Taylor series of a one-variable analytic germ at the origin. Equal Taylor
series give equal germs. -/

noncomputable section
set_option autoImplicit false
open scoped PowerSeries Topology
namespace GapLaw.IntegralKernel.TaylorGerm
open PowerSeries Filter
variable {F : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]

def taylor (f : F → F) : F⟦X⟧ :=
  PowerSeries.mk (fun n => iteratedDeriv n f 0 / (n.factorial : F))

omit [CompleteSpace F] [CharZero F] in
lemma coeff_taylor (f : F → F) (n : ℕ) :
    coeff n (taylor f)=iteratedDeriv n f 0/(n.factorial:F) := coeff_mk _ _

omit [CompleteSpace F] in
lemma factorial_ne (n : ℕ) : (n.factorial : F)≠0 := by
  exact_mod_cast n.factorial_ne_zero

lemma taylor_series_coeff {f : F → F} {p : FormalMultilinearSeries F F F}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) : coeff n (taylor f)=p.coeff n := by
  obtain ⟨r,hr⟩ := hp
  have h := hr.factorial_smul (1:F) n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at h
  simp only [Finset.prod_const_one,one_smul,
    nsmul_eq_mul] at h
  rw [coeff_taylor]
  change iteratedDeriv n f 0/(n.factorial:F)=p n (fun _ => 1)
  exact (div_eq_iff (factorial_ne n)).mpr (by simpa only [mul_comm] using h.symm)

/-- Equality of Taylor series gives equality of analytic germs. -/
theorem eventuallyEq_of_taylor_eq {f g : F → F}
    (hf : AnalyticAt F f 0) (hg : AnalyticAt F g 0) (ht : taylor f=taylor g) :
    f=ᶠ[𝓝 0] g := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  have hc : p.coeff=q.coeff := by
    funext n
    rw [← taylor_series_coeff hp n,← taylor_series_coeff hq n,ht]
  have hpq : p=q := by
    ext n
    rw [p.apply_eq_prod_smul_coeff,q.apply_eq_prod_smul_coeff,hc]
  rw [hpq] at hp
  filter_upwards [hp.eventually_hasSum_sub,hq.eventually_hasSum_sub] with z hz1 hz2
  exact hz1.unique hz2

end GapLaw.IntegralKernel.TaylorGerm
