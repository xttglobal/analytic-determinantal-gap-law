/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.FiniteCycles
import GapLaw.IntegralKernel.FiniteTruncation
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BigOperators
namespace GapLaw.IntegralKernel.KernelLimits
open FiniteCycles
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

def mass (μ : Measure α) : ℝ := μ.real Set.univ
omit [IsFiniteMeasure μ] in
lemma mass_nonneg : 0≤mass μ := ENNReal.toReal_nonneg

lemma iterate_measurable (K : α → α → ℂ)
    (hK : StronglyMeasurable (fun z : α × α => K z.1 z.2)) (n : ℕ) :
    StronglyMeasurable (fun z : α × α => iterate μ K n z.1 z.2) := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    have h1 : StronglyMeasurable (fun z : (α × α) × α => K z.1.1 z.2) :=
      hK.comp_measurable (measurable_fst.fst.prodMk measurable_snd)
    have h2 : StronglyMeasurable (fun z : (α × α) × α => iterate μ K n z.2 z.1.2) :=
      ih.comp_measurable (measurable_snd.prodMk measurable_fst.snd)
    simpa only [iterate,Pi.mul_apply] using (h1.mul h2).integral_prod_right' (ν:=μ)

lemma iterate_bound (K : α → α → ℂ) (M : ℝ) (hM : 0≤M)
    (hK : ∀ x y, ‖K x y‖≤M) (n : ℕ) (x y : α) :
    ‖iterate μ K n x y‖≤M^(n+1)*(mass μ)^n := by
  induction n generalizing x y with
  | zero => simpa only [iterate,Nat.zero_add,pow_zero,pow_one,mul_one] using hK x y
  | succ n ih =>
    rw [iterate]
    calc
      _ ≤ (M*(M^(n+1)*(mass μ)^n))*mass μ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall (fun z : α => by
          rw [norm_mul]
          exact mul_le_mul (hK x z) (ih z y) (norm_nonneg _) hM))
      _ = _ := by rw [pow_succ,pow_succ]; ring

lemma iterate_diagonal_integrable (K : α → α → ℂ)
    (hK : StronglyMeasurable (fun z : α × α => K z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ x y, ‖K x y‖≤M) (n : ℕ) :
    Integrable (fun x => iterate μ K n x x) μ := by
  apply (integrable_const (M^(n+1)*(mass μ)^n)).mono'
    ((iterate_measurable K hK n).comp_measurable (measurable_id.prodMk measurable_id)).aestronglyMeasurable
  exact Eventually.of_forall (fun x => iterate_bound K M hM hb n x x)

/-- Bounded pointwise-convergent measurable kernels have convergent
iterated kernels; the proof uses dominated convergence at every order. -/
theorem iterate_tendsto (Kseq : ℕ → α → α → ℂ) (K : α → α → ℂ)
    (hseq : ∀ N, StronglyMeasurable (fun z : α × α => Kseq N z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ N x y, ‖Kseq N x y‖≤M)
    (hlim : ∀ x y, Tendsto (fun N => Kseq N x y) atTop (𝓝 (K x y)))
    (n : ℕ) (x y : α) :
    Tendsto (fun N => iterate μ (Kseq N) n x y) atTop (𝓝 (iterate μ K n x y)) := by
  induction n generalizing x y with
  | zero => exact hlim x y
  | succ n ih =>
    have hm (N : ℕ) : AEStronglyMeasurable (fun z =>
        Kseq N x z*iterate μ (Kseq N) n z y) μ := by
      have hl : StronglyMeasurable (fun z : α => Kseq N x z) :=
        (hseq N).comp_measurable (measurable_const.prodMk measurable_id)
      have hr : StronglyMeasurable (fun z : α => iterate μ (Kseq N) n z y) :=
        (iterate_measurable (Kseq N) (hseq N) n).comp_measurable
          (measurable_id.prodMk measurable_const)
      exact (hl.mul hr).aestronglyMeasurable
    have hbound (N : ℕ) : ∀ᵐ z ∂μ,
        ‖Kseq N x z*iterate μ (Kseq N) n z y‖≤M*(M^(n+1)*(mass μ)^n) := by
      apply Eventually.of_forall
      intro z
      rw [norm_mul]
      exact mul_le_mul (hb N x z) (iterate_bound (Kseq N) M hM (hb N) n z y)
        (norm_nonneg _) hM
    have hconv : ∀ᵐ z ∂μ, Tendsto
        (fun N => Kseq N x z*iterate μ (Kseq N) n z y) atTop
        (𝓝 (K x z*iterate μ K n z y)) :=
      Eventually.of_forall (fun z => (hlim x z).mul (ih z y))
    simpa only [iterate] using tendsto_integral_of_dominated_convergence
      (fun _ : α => M*(M^(n+1)*(mass μ)^n)) hm (integrable_const _) hbound hconv

/-- Every cycle integral converges under the same bounded pointwise
kernel convergence. -/
theorem cycle_integral_tendsto (Kseq : ℕ → α → α → ℂ) (K : α → α → ℂ)
    (hseq : ∀ N, StronglyMeasurable (fun z : α × α => Kseq N z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ N x y, ‖Kseq N x y‖≤M)
    (hlim : ∀ x y, Tendsto (fun N => Kseq N x y) atTop (𝓝 (K x y))) (n : ℕ) :
    Tendsto (fun N => ∫ x, iterate μ (Kseq N) n x x ∂μ) atTop
      (𝓝 (∫ x, iterate μ K n x x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ : α => M^(n+1)*(mass μ)^n)
  · intro N
    exact ((iterate_measurable (Kseq N) (hseq N) n).comp_measurable
      (measurable_id.prodMk measurable_id)).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact Eventually.of_forall (fun x => iterate_bound (Kseq N) M hM (hb N) n x x)
  · exact Eventually.of_forall (fun x => iterate_tendsto Kseq K hseq M hM hb hlim n x x)

omit [IsFiniteMeasure μ] in
/-- A single full-measure representative set controls every iterated kernel,
including the diagonal. Product almost-everywhere equality alone is insufficient. -/
theorem iterate_congr_on (K L : α → α → ℂ) (E : Set α)
    (hE : ∀ᵐ x ∂μ, x ∈ E) (hKL : ∀ x ∈ E, ∀ y ∈ E, K x y=L x y)
    (n : ℕ) (x : α) (hx : x ∈ E) (y : α) (hy : y ∈ E) :
    iterate μ K n x y=iterate μ L n x y := by
  induction n generalizing x y with
  | zero => exact hKL x hx y hy
  | succ n ih =>
    apply integral_congr_ae
    filter_upwards [hE] with z hz
    rw [hKL x hx z hz,ih z hz y hy]

/-- A bounded pointwise limit has measurable, integrable cycles. -/
theorem limit_cycles_integrable (Kseq : ℕ → α → α → ℂ) (K : α → α → ℂ)
    (hseq : ∀ N, StronglyMeasurable (fun z : α × α => Kseq N z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ N x y, ‖Kseq N x y‖≤M)
    (hlim : ∀ x y, Tendsto (fun N => Kseq N x y) atTop (𝓝 (K x y))) (n : ℕ) :
    Integrable (fun x => iterate μ K n x x) μ := by
  have hm : StronglyMeasurable (fun z : α × α => K z.1 z.2) :=
    stronglyMeasurable_of_tendsto atTop hseq
      (tendsto_pi_nhds.mpr (fun z => hlim z.1 z.2))
  have hK (x y : α) : ‖K x y‖≤M :=
    le_of_tendsto (hlim x y).norm (Eventually.of_forall (fun N => hb N x y))
  exact iterate_diagonal_integrable K hm M hM hK n

open Foundations Foundations.HilbertTrace Foundations.Fredholm

/-- A transfer lemma: finite trace identities, nuclear convergence and
bounded kernel convergence imply every infinite trace-cycle identity. -/
theorem trace_cycles_of_approximants
    (Aseq : ℕ → NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (hA : Tendsto Aseq atTop (𝓝 A))
    (Kseq : ℕ → α → α → ℂ) (K : α → α → ℂ)
    (hseq : ∀ N, StronglyMeasurable (fun z : α × α => Kseq N z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ N x y, ‖Kseq N x y‖≤M)
    (hlim : ∀ x y, Tendsto (fun N => Kseq N x y) atTop (𝓝 (K x y)))
    (hfinite : ∀ N n, trace (positivePower (Aseq N) n)=
      ∫ x, iterate μ (Kseq N) n x x ∂μ) (n : ℕ) :
    Integrable (fun x => iterate μ K n x x) μ ∧
      trace (positivePower A n)=∫ x, iterate μ K n x x ∂μ := by
  constructor
  · exact limit_cycles_integrable Kseq K hseq M hM hb hlim n
  · have ht := trace_tendsto (positivePower_tendsto Aseq A hA n)
    have hk := cycle_integral_tendsto (μ:=μ) Kseq K hseq M hM hb hlim n
    simp_rw [hfinite] at ht
    exact tendsto_nhds_unique ht hk
end GapLaw.IntegralKernel.KernelLimits
