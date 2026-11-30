/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.PolynomialFeatures
import Mathlib.Topology.Order.Compact
noncomputable section
set_option autoImplicit false
open scoped Topology
namespace GapLaw.IntegralKernel.AnalyticCover

/-- A real analytic patch carries its convergent multilinear series and a
rectangle radius `r` with `2r` below the convergence radius. -/
structure Patch (f : ℝ × ℝ → ℂ) where
  a : ℝ
  b : ℝ
  r : NNReal
  R : ENNReal
  p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ
  positive : 0<r
  analytic : HasFPowerSeriesOnBall f p (a,b) R
  small : ((2*r : NNReal) : ENNReal)<R

def Patch.horizontal {f : ℝ × ℝ → ℂ} (P : Patch f) : Set ℝ :=
  Set.Ioo (P.a-P.r) (P.a+P.r)
def Patch.vertical {f : ℝ × ℝ → ℂ} (P : Patch f) : Set ℝ :=
  Set.Ioo (P.b-P.r) (P.b+P.r)
def Patch.box {f : ℝ × ℝ → ℂ} (P : Patch f) : Set (ℝ × ℝ) :=
  P.horizontal ×ˢ P.vertical

lemma Patch.open_box {f : ℝ × ℝ → ℂ} (P : Patch f) : IsOpen P.box :=
  isOpen_Ioo.prod isOpen_Ioo
lemma Patch.center_mem {f : ℝ × ℝ → ℂ} (P : Patch f) : (P.a,P.b)∈P.box := by
  have hr : (0:ℝ)<P.r := by exact_mod_cast P.positive
  constructor <;> constructor <;> dsimp [Patch.horizontal,Patch.vertical] <;> linarith

lemma exists_patch (f : ℝ × ℝ → ℂ) (a b : ℝ) (hf : AnalyticAt ℝ f (a,b)) :
    ∃ P : Patch f, P.a=a ∧ P.b=b := by
  rcases hf with ⟨p,R,hp⟩
  obtain ⟨q,hq0,hqR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let r : NNReal := q/2
  have hq : 0<q := by exact_mod_cast hq0
  have hr0 : 0<r := div_pos hq (by norm_num)
  have htwo : 2*r=q := by dsimp [r]; field_simp
  have hr : ((2*r : NNReal) : ENNReal)<R := by rw [htwo]; exact hqR
  exact ⟨⟨a,b,r,R,p,hr0,hp,hr⟩,rfl,rfl⟩

/-- Compact real intervals, or arbitrary compact real sets, admit a finite
rectangle cover by convergent analytic patches. Empty products are allowed. -/
theorem finite_cover (f : ℝ × ℝ → ℂ) (I J : Set ℝ)
    (hI : IsCompact I) (hJ : IsCompact J)
    (hf : ∀ z∈I ×ˢ J, AnalyticAt ℝ f z) :
    ∃ Q : Finset (Patch f), ∀ x∈I, ∀ y∈J,
      ∃ P∈Q, x∈P.horizontal ∧ y∈P.vertical := by
  classical
  have hcover : I ×ˢ J⊆⋃ P : Patch f, P.box := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨P,ha,hb⟩ := exists_patch f x y (hf (x,y) hxy)
    apply Set.mem_iUnion.mpr
    refine ⟨P,?_⟩
    have hcenter := P.center_mem
    simpa only [ha,hb] using hcenter
  obtain ⟨Q,hQ⟩ := (hI.prod hJ).elim_finite_subcover Patch.box Patch.open_box hcover
  refine ⟨Q,?_⟩
  intro x hx y hy
  have h := hQ (show (x,y)∈I ×ˢ J from ⟨hx,hy⟩)
  rcases Set.mem_iUnion.mp h with ⟨P,hP⟩
  rcases Set.mem_iUnion.mp hP with ⟨hPQ,hxy⟩
  exact ⟨P,hPQ,hxy⟩
end GapLaw.IntegralKernel.AnalyticCover
