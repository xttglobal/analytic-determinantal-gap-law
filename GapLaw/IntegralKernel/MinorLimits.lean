/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.CycleCube
import Mathlib.Topology.Instances.Matrix
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped BigOperators Topology
namespace GapLaw.IntegralKernel.MinorLimits
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant of kernel values at the independent coordinates. -/
def kernelMinor (K : α → α → ℂ) (x : ι → α) : ℂ :=
  Matrix.det (Matrix.of (fun i j => K (x i) (x j)))

omit [MeasurableSpace α] [IsFiniteMeasure μ] in
/-- The elementary permutation bound covers every finite size, including zero. -/
lemma minor_bound (K : α → α → ℂ) (M : ℝ) (hM : 0≤M)
    (hb : ∀ x y, ‖K x y‖≤M) (x : ι → α) :
    ‖kernelMinor K x‖≤((Fintype.card ι).factorial:ℝ)*M^(Fintype.card ι) := by
  classical
  rw [kernelMinor,Matrix.det_apply]
  calc
    ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, K (x (σ i)) (x i)‖
      ≤ ∑ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • ∏ i, K (x (σ i)) (x i)‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ∏ i, ‖K (x (σ i)) (x i)‖ := by
      simp only [norm_units_zsmul,norm_prod]
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ _i : ι, M := by
      apply Finset.sum_le_sum
      intro σ _
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hb (x (σ i)) (x i))
    _ = ((Fintype.card ι).factorial:ℝ)*M^(Fintype.card ι) := by
      simp [Fintype.card_perm]

omit [IsFiniteMeasure μ] in
lemma minor_measurable (K : α → α → ℂ)
    (hK : StronglyMeasurable (fun z : α × α => K z.1 z.2)) :
    StronglyMeasurable (kernelMinor (ι:=ι) K) := by
  classical
  change StronglyMeasurable (fun x : ι → α => Matrix.det (Matrix.of (fun i j => K (x i) (x j))))
  simp only [Matrix.det_apply',Matrix.of_apply]
  apply Finset.stronglyMeasurable_fun_sum
  intro σ _
  apply StronglyMeasurable.const_mul
  apply Finset.stronglyMeasurable_fun_prod
  intro i _
  have hm : Measurable (fun x : ι → α => (x (σ i),x i)) :=
    (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
  exact hK.comp_measurable hm

lemma minor_integrable (K : α → α → ℂ)
    (hK : StronglyMeasurable (fun z : α × α => K z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ x y, ‖K x y‖≤M) :
    Integrable (kernelMinor (ι:=ι) K) (Measure.pi (fun _ : ι => μ)) := by
  apply (integrable_const (((Fintype.card ι).factorial:ℝ)*M^(Fintype.card ι))).mono'
  · exact (minor_measurable K hK).aestronglyMeasurable
  · exact Eventually.of_forall (minor_bound K M hM hb)

omit [IsFiniteMeasure μ] [MeasurableSpace α] in
lemma minor_tendsto (Kseq : ℕ → α → α → ℂ) (K : α → α → ℂ)
    (hlim : ∀ x y, Tendsto (fun N => Kseq N x y) atTop (𝓝 (K x y))) (x : ι → α) :
    Tendsto (fun N => kernelMinor (Kseq N) x) atTop (𝓝 (kernelMinor K x)) := by
  have hm : Tendsto (fun N => Matrix.of (fun i j : ι => Kseq N (x i) (x j))) atTop
      (𝓝 (Matrix.of (fun i j : ι => K (x i) (x j)))) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => hlim (x i) (x j)))
  exact (continuous_id.matrix_det.continuousAt.tendsto.comp hm)

/-- Bounded kernel convergence implies convergence of every
minor integral by finite-size determinant bounds and dominated convergence. -/
theorem minor_integral_tendsto (Kseq : ℕ → α → α → ℂ) (K : α → α → ℂ)
    (hseq : ∀ N, StronglyMeasurable (fun z : α × α => Kseq N z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ N x y, ‖Kseq N x y‖≤M)
    (hlim : ∀ x y, Tendsto (fun N => Kseq N x y) atTop (𝓝 (K x y))) :
    Tendsto (fun N => ∫ x : ι → α, kernelMinor (Kseq N) x ∂Measure.pi (fun _ : ι => μ))
      atTop (𝓝 (∫ x : ι → α, kernelMinor K x ∂Measure.pi (fun _ : ι => μ))) := by
  apply tendsto_integral_of_dominated_convergence
    (fun _ : ι → α => ((Fintype.card ι).factorial:ℝ)*M^(Fintype.card ι))
  · intro N
    exact (minor_measurable (Kseq N) (hseq N)).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact Eventually.of_forall (minor_bound (Kseq N) M hM (hb N))
  · exact Eventually.of_forall (minor_tendsto Kseq K hlim)

/-- The bounded pointwise limit also has each integrable minor,
with measurability and its bound derived from the approximating kernels. -/
theorem limit_minor_integrable (Kseq : ℕ → α → α → ℂ) (K : α → α → ℂ)
    (hseq : ∀ N, StronglyMeasurable (fun z : α × α => Kseq N z.1 z.2))
    (M : ℝ) (hM : 0≤M) (hb : ∀ N x y, ‖Kseq N x y‖≤M)
    (hlim : ∀ x y, Tendsto (fun N => Kseq N x y) atTop (𝓝 (K x y))) :
    Integrable (kernelMinor (ι:=ι) K) (Measure.pi (fun _ : ι => μ)) := by
  have hm : StronglyMeasurable (fun z : α × α => K z.1 z.2) :=
    stronglyMeasurable_of_tendsto atTop hseq
      (tendsto_pi_nhds.mpr (fun z => hlim z.1 z.2))
  have hK (x y : α) : ‖K x y‖≤M :=
    le_of_tendsto (hlim x y).norm (Eventually.of_forall (fun N => hb N x y))
  exact minor_integrable K hm M hM hK

omit [IsFiniteMeasure μ] in
/-- One full-measure square transports every finite kernel minor,
including repeated coordinates and the empty-coordinate determinant. -/
lemma minor_congr_on [SigmaFinite μ] (K L : α → α → ℂ) (E : Set α)
    (hE : ∀ᵐ x ∂μ, x∈E) (he : ∀ x∈E, ∀ y∈E, K x y=L x y) :
    kernelMinor (ι:=ι) K=ᵐ[Measure.pi (fun _ : ι => μ)] kernelMinor L := by
  have hcoords : ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), ∀ i, x i∈E :=
    ae_all_iff.mpr (fun i => (Measure.tendsto_eval_ae_ae (μ:=fun _ : ι => μ)
      (i:=i)).eventually hE)
  filter_upwards [hcoords] with x hx
  apply congrArg Matrix.det
  ext i j
  exact he (x i) (hx i) (x j) (hx j)

end GapLaw.IntegralKernel.MinorLimits
