/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.FredholmMinorFinite
import GapLaw.IntegralKernel.MinorLimits
import GapLaw.IntegralKernel.KernelUniqueness
import GapLaw.IntegralKernel.CycleApproximation
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped BigOperators Topology
namespace GapLaw.IntegralKernel.KernelMinors
open Foundations Foundations.Fredholm Foundations.HilbertTrace
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The approximation families have finite-rank operators by their
L2 synthesis/analysis factorization. -/
lemma approximation_finite {K : ℝ → ℝ → ℂ}
    {A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ)}
    (q : CycleApproximation.Approximation (μ:=μ) K A) (N : ℕ) :
    IsFiniteRank (q.sequence.operator N).toContinuousLinearMap := by
  classical
  letI := q.sequence.finite N
  apply finiteRank_of_factorization _
    (L2Kernel.synthesis (q.sequence.left N)) (L2Kernel.analysis (q.sequence.right N))
  exact L2Kernel.finite_factorization _ _

/-- Finite-feature identities and dominated convergence identify
every Taylor derivative of the infinite Fredholm determinant. -/
theorem approximation_minor {K : ℝ → ℝ → ℂ}
    {A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ)}
    (q : CycleApproximation.Approximation (μ:=μ) K A) (n : ℕ) :
    Integrable (MinorLimits.kernelMinor (ι:=Fin n) K) (Measure.pi (fun _ : Fin n => μ)) ∧
    iteratedDeriv n (fredholmDet A) 0=
      ∫ x : Fin n → ℝ, MinorLimits.kernelMinor K x ∂Measure.pi (fun _ : Fin n => μ) := by
  classical
  obtain ⟨E,hE,hcommon⟩ := q.common
  have he (N : ℕ) : iteratedDeriv n (fredholmDet (q.sequence.operator N)) 0=
      ∫ x : Fin n → ℝ, MinorLimits.kernelMinor (q.raw N) x
        ∂Measure.pi (fun _ : Fin n => μ) := by
    letI := q.sequence.finite N
    have h := (FredholmMinorFinite.finite_derivative_minor
      (q.sequence.left N) (q.sequence.right N) n).2
    exact h.trans (integral_congr_ae
      (MinorLimits.minor_congr_on (q.sequence.kernel N) (q.raw N) E hE (hcommon N)))
  have ht := FredholmTaylor.iterated_deriv_tendsto q.sequence.operator
    (approximation_finite q) A q.nuclear n 0
  have hi := MinorLimits.minor_integral_tendsto (μ:=μ) (ι:=Fin n) q.raw K
    q.measurable q.bound q.nonnegative q.bounded q.convergent
  have hi' : Tendsto (fun N => iteratedDeriv n (fredholmDet (q.sequence.operator N)) 0)
      atTop (𝓝 (∫ x : Fin n → ℝ, MinorLimits.kernelMinor K x
        ∂Measure.pi (fun _ : Fin n => μ))) := by
    simpa only [he] using hi
  exact ⟨MinorLimits.limit_minor_integrable (μ:=μ) q.raw K q.measurable q.bound
    q.nonnegative q.bounded q.convergent,tendsto_nhds_unique ht hi'⟩

/-- The entire Fredholm determinant is the full minor integral
series; convergence follows from its entire Taylor expansion. -/
theorem approximation_series {K : ℝ → ℝ → ℂ}
    {A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ)}
    (q : CycleApproximation.Approximation (μ:=μ) K A) (z : ℂ) :
    HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)*
      (∫ x : Fin n → ℝ, MinorLimits.kernelMinor K x
        ∂Measure.pi (fun _ : Fin n => μ))) (fredholmDet A z) := by
  have h := FredholmTaylor.hasSum A z
  simp_rw [(approximation_minor q _).2] at h
  apply h.congr_fun
  intro n
  rw [div_eq_mul_inv]
  ring

/-- Analyticity on a compact rectangle constructs a nuclear integral
operator and its entire Fredholm minor integral series. -/
theorem compact_kernel_minor_series (f : ℝ × ℝ → ℂ) (I J : Set ℝ)
    (hI : IsCompact I) (hJ : IsCompact J) (hf : ∀ z∈I ×ˢ J, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ),
      KernelAssembly.Realizes (μ:=μ) (PolynomialFeatures.rectangle f I J) A ∧
      (∀ n : ℕ, Integrable
        (MinorLimits.kernelMinor (ι:=Fin n) (PolynomialFeatures.rectangle f I J))
        (Measure.pi (fun _ : Fin n => μ))) ∧
      ∀ z : ℂ, HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)*
        (∫ x : Fin n → ℝ, MinorLimits.kernelMinor (PolynomialFeatures.rectangle f I J) x
          ∂Measure.pi (fun _ : Fin n => μ))) (fredholmDet A z) := by
  obtain ⟨A,hA,⟨q⟩⟩ := CycleApproximation.compact_kernel_approximation (μ:=μ) f I J hI hJ hf
  exact ⟨A,hA,fun n => (approximation_minor q n).1,approximation_series q⟩

/-- The original uncut analytic kernel on a compact real set has its
Fredholm determinant as a full Lebesgue-cube minor series, at every
scalar. The empty compact set and the order-zero determinant are included. -/
theorem compact_lebesgue_minor_series (f : ℝ × ℝ → ℂ) (I : Set ℝ)
    (hI : IsCompact I) (hf : ∀ z∈I ×ˢ I, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 (volume.restrict I)) (Lp ℂ 2 (volume.restrict I)),
      KernelAssembly.Realizes (μ:=volume.restrict I) (fun x y => f (x,y)) A ∧
      (∀ n : ℕ, Integrable (fun x : Fin n → ℝ =>
        Matrix.det (Matrix.of (fun a b : Fin n => f (x a,x b))))
        (volume.restrict (Set.univ.pi (fun _ : Fin n => I)))) ∧
      ∀ z : ℂ, HasSum (fun n : ℕ => z^n/(n.factorial:ℂ)*
        (∫ x : Fin n → ℝ in Set.univ.pi (fun _ : Fin n => I),
          Matrix.det (Matrix.of (fun a b : Fin n => f (x a,x b))))) (fredholmDet A z) := by
  letI : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr hI.measure_lt_top.ne
  obtain ⟨A,hA,hint,hseries⟩ := compact_kernel_minor_series (μ:=volume.restrict I) f I I hI hI hf
  have hmem : ∀ᵐ x ∂volume.restrict I, x∈I := ae_restrict_mem hI.isClosed.measurableSet
  have he (x : ℝ) (hx : x∈I) (y : ℝ) (hy : y∈I) :
      PolynomialFeatures.rectangle f I I x y=f (x,y) := by
    simp [PolynomialFeatures.rectangle,hx,hy]
  have hm (n : ℕ) : (Measure.pi (fun _ : Fin n => volume.restrict I))=
      volume.restrict (Set.univ.pi (fun _ : Fin n => I)) := by
    rw [volume_pi,Measure.restrict_pi_pi]
  have hminor (n : ℕ) := MinorLimits.minor_congr_on (ι:=Fin n)
    (PolynomialFeatures.rectangle f I I) (fun x y => f (x,y)) I hmem he
  refine ⟨A,KernelUniqueness.congr_on _ _ I hmem he A hA,?_,?_⟩
  · intro n
    have hh := (hint n).congr (hminor n)
    change Integrable (fun x : Fin n → ℝ =>
      Matrix.det (Matrix.of (fun a b : Fin n => f (x a,x b))))
      (Measure.pi (fun _ : Fin n => volume.restrict I)) at hh
    simpa only [hm n] using hh
  · intro z
    apply (hseries z).congr_fun
    intro n
    rw [integral_congr_ae (hminor n),hm n]
    rfl
end GapLaw.IntegralKernel.KernelMinors
