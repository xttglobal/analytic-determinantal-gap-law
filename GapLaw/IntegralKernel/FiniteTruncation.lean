/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.PolynomialFeatures
import Foundations.Fredholm.Construction.PowerContinuity
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BigOperators
namespace GapLaw.IntegralKernel.FiniteTruncation
open Foundations Foundations.HilbertTrace Foundations.Fredholm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable (ι : ℕ → Type*) [∀ n, Fintype (ι n)]

def Prefix (N : ℕ) := Σ n : Fin N, ι n.val
instance prefixFintype (N : ℕ) : Fintype (Prefix ι N) :=
  inferInstanceAs (Fintype (Σ n : Fin N, ι n.val))
def lift {N : ℕ} (i : Prefix ι N) : Σ n : ℕ, ι n := ⟨i.1.val,i.2⟩

def operator (v w : (Σ n : ℕ, ι n) → Lp ℂ 2 μ) (N : ℕ) :
    NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  L2Kernel.finiteOperator (fun i : Prefix ι N => v (lift ι i))
    (fun i : Prefix ι N => w (lift ι i))


lemma operator_eq_blocks (v w : (Σ n : ℕ, ι n) → Lp ℂ 2 μ) (N : ℕ) :
    operator ι v w N=∑ n∈Finset.range N, ∑ s : ι n, L2Kernel.separated (v ⟨n,s⟩) (w ⟨n,s⟩) := by
  classical
  unfold operator L2Kernel.finiteOperator
  change (∑ i : Σ n : Fin N, ι n.val,
    L2Kernel.separated (v ⟨i.1.val,i.2⟩) (w ⟨i.1.val,i.2⟩))=_
  rw [Fintype.sum_sigma]
  exact Fin.sum_univ_eq_sum_range
    (fun n => ∑ s : ι n, L2Kernel.separated (v ⟨n,s⟩) (w ⟨n,s⟩)) N


/-- Whole finite degree blocks converge in the nuclear norm. -/
theorem tendsto (v w : (Σ n : ℕ, ι n) → Lp ℂ 2 μ)
    (hm : Summable (fun i => ‖v i‖*‖w i‖)) :
    Tendsto (operator ι v w) atTop (𝓝 (L2Series.operator v w)) := by
  have hs := L2Series.separated_summable v w hm
  have hg : Summable (fun n => ∑ s : ι n, L2Kernel.separated (v ⟨n,s⟩) (w ⟨n,s⟩)) := by
    simpa only [tsum_fintype] using hs.sigma
  have hsum : (∑' n, ∑ s : ι n, L2Kernel.separated (v ⟨n,s⟩) (w ⟨n,s⟩))=
      L2Series.operator v w := by
    simpa only [L2Series.operator,tsum_fintype] using hs.tsum_sigma.symm
  have he : operator ι v w=(fun N => ∑ n∈Finset.range N,
      ∑ s : ι n, L2Kernel.separated (v ⟨n,s⟩) (w ⟨n,s⟩)) :=
    funext (operator_eq_blocks ι v w)
  rw [he,←hsum]
  exact hg.hasSum.tendsto_sum_nat

/-- Each whole-block truncation is a finite-rank map, including N=0. -/
theorem finite_rank (v w : (Σ n : ℕ, ι n) → Lp ℂ 2 μ) (N : ℕ) :
    IsFiniteRank (operator ι v w N).toContinuousLinearMap := by
  apply finiteRank_of_factorization _
    (L2Kernel.synthesis (fun i : Prefix ι N => v (lift ι i)))
    (L2Kernel.analysis (fun i : Prefix ι N => w (lift ι i)))
  exact L2Kernel.finite_factorization _ _

/-- Whole-block determinant truncations converge uniformly on every closed disk. -/
theorem determinant_uniform (v w : (Σ n : ℕ, ι n) → Lp ℂ 2 μ)
    (hm : Summable (fun i => ‖v i‖*‖w i‖)) (d : ℝ) (hd : 0≤d) :
    TendstoUniformlyOn (fun N => fredholmDet (operator ι v w N))
      (fredholmDet (L2Series.operator v w)) atTop (Metric.closedBall 0 d) :=
  tendstoUniformlyOn_fredholmDet_of_tendsto _ _ (tendsto ι v w hm) d hd

/-- Every positive trace power of the whole-block approximants converges. -/
theorem trace_power_tendsto (v w : (Σ n : ℕ, ι n) → Lp ℂ 2 μ)
    (hm : Summable (fun i => ‖v i‖*‖w i‖)) (n : ℕ) :
    Tendsto (fun N => trace (positivePower (operator ι v w N) n)) atTop
      (𝓝 (trace (positivePower (L2Series.operator v w) n))) :=
  trace_tendsto (positivePower_tendsto _ _ (tendsto ι v w hm) n)
end GapLaw.IntegralKernel.FiniteTruncation
