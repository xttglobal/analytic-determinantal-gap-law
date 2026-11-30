/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.PolynomialCycles
import GapLaw.IntegralKernel.KernelAssembly
import Foundations.Fredholm.Construction.LogAnalytic
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology BigOperators ComplexConjugate
namespace GapLaw.IntegralKernel.CycleApproximation
open Foundations Foundations.HilbertTrace Foundations.Fredholm
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Finite L2 feature families, allowed to grow with the truncation order. -/
structure FiniteSequence (μ : Measure ℝ) where
  indices : ℕ → Type
  finite : ∀ N, Fintype (indices N)
  left : ∀ N, indices N → Lp ℂ 2 μ
  right : ∀ N, indices N → Lp ℂ 2 μ

def FiniteSequence.operator (q : FiniteSequence μ) (N : ℕ) :
    NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ) :=
  letI := q.finite N
  L2Kernel.finiteOperator (q.left N) (q.right N)

def FiniteSequence.kernel (q : FiniteSequence μ) (N : ℕ) (x y : ℝ) : ℂ :=
  letI := q.finite N
  L2Kernel.finiteKernel (q.left N) (q.right N) x y

/-- Approximation data: finite features, nuclear convergence and one common
representative set. -/
structure Approximation (K : ℝ → ℝ → ℂ) (A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ)) where
  sequence : FiniteSequence μ
  raw : ℕ → ℝ → ℝ → ℂ
  measurable : ∀ N, StronglyMeasurable (fun z : ℝ × ℝ => raw N z.1 z.2)
  bound : ℝ
  nonnegative : 0≤bound
  bounded : ∀ N x y, ‖raw N x y‖≤bound
  convergent : ∀ x y, Tendsto (fun N => raw N x y) atTop (𝓝 (K x y))
  nuclear : Tendsto sequence.operator atTop (𝓝 A)
  common : ∃ E : Set ℝ, (∀ᵐ x ∂μ, x∈E) ∧ ∀ N x, x∈E → ∀ y, y∈E →
    sequence.kernel N x y=raw N x y

/-- Finite trace cycles and dominated convergence give every infinite trace cycle. -/
theorem Approximation.cycles {K : ℝ → ℝ → ℂ} {A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ)}
    (q : Approximation (μ:=μ) K A) (n : ℕ) :
    Integrable (fun x => FiniteCycles.iterate μ K n x x) μ ∧
      trace (positivePower A n)=∫ x, FiniteCycles.iterate μ K n x x ∂μ := by
  classical
  obtain ⟨E,hE,hK⟩ := q.common
  apply KernelLimits.trace_cycles_of_approximants q.sequence.operator A q.nuclear q.raw K
    q.measurable q.bound q.nonnegative q.bounded q.convergent _ n
  intro N k
  letI := q.sequence.finite N
  apply (FiniteCycles.higher_cycle (q.sequence.left N) (q.sequence.right N) k).2.trans
  apply integral_congr_ae
  filter_upwards [hE] with x hx
  exact KernelLimits.iterate_congr_on _ _ E hE (hK N) k x hx x hx

/-- Empty finite families realize the zero approximation at every order. -/
def zero : Approximation (μ:=μ) (fun _ _ => 0) 0 where
  sequence := ⟨fun _ => Empty,fun _ => inferInstance,(fun _ i => nomatch i),(fun _ i => nomatch i)⟩
  raw := fun _ _ _ => 0
  measurable := fun _ => stronglyMeasurable_const
  bound := 0
  nonnegative := le_rfl
  bounded := by intros; simp
  convergent := by intros; exact tendsto_const_nhds
  nuclear := by
    change Tendsto (fun _ : ℕ => L2Kernel.finiteOperator
      (fun i : Empty => (nomatch i : Lp ℂ 2 μ))
      (fun i : Empty => (nomatch i : Lp ℂ 2 μ))) atTop (𝓝 0)
    simp [L2Kernel.finiteOperator]
  common := by
    refine ⟨Set.univ,Eventually.of_forall (fun _ => Set.mem_univ _),?_⟩
    intros
    simp [FiniteSequence.kernel,L2Kernel.finiteKernel]

variable {ι : Type} [Fintype ι]

/-- Finite assemblies concatenate the feature families. -/
def FiniteSequence.sum (q : ι → FiniteSequence μ) : FiniteSequence μ where
  indices := fun N => Σ i : ι, (q i).indices N
  finite := fun N => by
    letI : ∀ i, Fintype ((q i).indices N) := fun i => (q i).finite N
    exact inferInstance
  left := fun N j => (q j.1).left N j.2
  right := fun N j => (q j.1).right N j.2

omit [IsFiniteMeasure μ] in
lemma FiniteSequence.sum_operator (q : ι → FiniteSequence μ) (N : ℕ) :
    (sum q).operator N=∑ i, (q i).operator N := by
  classical
  letI : ∀ i, Fintype ((q i).indices N) := fun i => (q i).finite N
  change (∑ j : Σ i : ι, (q i).indices N,
    L2Kernel.separated ((q j.1).left N j.2) ((q j.1).right N j.2))=_
  rw [Fintype.sum_sigma]
  rfl

omit [IsFiniteMeasure μ] in
lemma FiniteSequence.sum_kernel (q : ι → FiniteSequence μ) (N : ℕ) (x y : ℝ) :
    (sum q).kernel N x y=∑ i, (q i).kernel N x y := by
  classical
  letI : ∀ i, Fintype ((q i).indices N) := fun i => (q i).finite N
  change (∑ j : Σ i : ι, (q i).indices N,
    (q j.1).left N j.2 x*conj ((q j.1).right N j.2 y))=_
  rw [Fintype.sum_sigma]
  rfl

/-- Approximation data are closed under finite assembly, including mixed
cycles between different analytic patches and empty index families. -/
def sum (K : ι → ℝ → ℝ → ℂ) (A : ι → NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (q : ∀ i, Approximation (μ:=μ) (K i) (A i)) :
    Approximation (μ:=μ) (fun x y => ∑ i, K i x y) (∑ i, A i) := by
  classical
  refine ⟨FiniteSequence.sum (fun i => (q i).sequence),
    (fun N x y => ∑ i, (q i).raw N x y),?_,∑ i, (q i).bound,?_,?_,?_,?_,?_⟩
  · intro N
    exact Finset.stronglyMeasurable_fun_sum _ (fun i _ => (q i).measurable N)
  · exact Finset.sum_nonneg (fun i _ => (q i).nonnegative)
  · intro N x y
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (q i).bounded N x y))
  · intro x y
    exact tendsto_finsetSum _ (fun i _ => (q i).convergent x y)
  · change Tendsto (fun N => (FiniteSequence.sum (fun i => (q i).sequence)).operator N)
      atTop (𝓝 (∑ i, A i))
    simp_rw [FiniteSequence.sum_operator]
    exact tendsto_finsetSum Finset.univ (fun i _ => (q i).nuclear)
  · choose E hE hK using (fun i => (q i).common)
    refine ⟨{x | ∀ i, x∈E i},ae_all_iff.mpr hE,?_⟩
    intro N x hx y hy
    rw [FiniteSequence.sum_kernel]
    exact Finset.sum_congr rfl (fun i _ => hK i N x (hx i) y (hy i))

/-- Convergent analytic Taylor coefficients construct approximation data. -/
def polynomial (f : ℝ × ℝ → ℂ)
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℂ) (a b : ℝ) (R : ENNReal)
    (hp : HasFPowerSeriesOnBall f p (a,b) R) (r : NNReal)
    (hr : ((2*r : NNReal) : ENNReal)<R)
    (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hBS : S⊆Set.Icc (a-r) (a+r)) (hBT : T⊆Set.Icc (b-r) (b+r)) :
    Approximation (μ:=μ) (PolynomialFeatures.rectangle f S T)
      (PolynomialFeatures.operator (μ:=μ) S T hS hT a b r hBS hBT p) := by
  let v := PolynomialFeatures.left (μ:=μ) S hS a r hBS p
  let w := PolynomialFeatures.right (μ:=μ) T hT b r hBT
  have hrad := lt_of_lt_of_le hr hp.r_le
  refine ⟨⟨fun N => FiniteTruncation.Prefix (fun n => Finset (Fin n)) N,
    fun _ => inferInstance,fun _ i => v (FiniteTruncation.lift _ i),
    fun _ i => w (FiniteTruncation.lift _ i)⟩,
    PolynomialCycles.rawKernel S T a b p,
    PolynomialCycles.rawKernel_measurable S T hS hT a b p,
    ∑' n, PolynomialCycles.degreeMass p r n,
    tsum_nonneg (PolynomialCycles.degreeMass_nonneg p r),
    PolynomialCycles.rawKernel_bound S T a b r hBS hBT p hrad,?_,?_,?_⟩
  · intro x y
    exact (PolynomialCycles.rawKernel_uniform f p a b R hp r hr S T hBS hBT).tendsto_at (x,y)
  · exact FiniteTruncation.tendsto _ v w
      (PolynomialFeatures.feature_mass_summable S T hS hT a b r hBS hBT p hrad)
  · exact PolynomialCycles.finite_kernel_on_common_set S T hS hT a b r hBS hBT p
/-- Finite feature approximations for a general compact analytic kernel
are constructed from its Taylor patches and finite measurable partition. -/
theorem compact_kernel_approximation
    (f : ℝ × ℝ → ℂ) (I J : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J)
    (hf : ∀ z∈I ×ˢ J, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ),
      KernelAssembly.Realizes (μ:=μ) (PolynomialFeatures.rectangle f I J) A ∧
      Nonempty (Approximation (μ:=μ) (PolynomialFeatures.rectangle f I J) A) := by
  classical
  obtain ⟨Q,hQ⟩ := AnalyticCover.finite_cover f I J hI hJ hf
  let C : Q → Set ℝ := fun P => P.val.horizontal
  let D : Q → Set ℝ := fun P => P.val.vertical
  let S : Finset Q × Finset Q → Set ℝ := fun c => RectanglePartition.atom I C c.1
  let T : Finset Q × Finset Q → Set ℝ := fun c => RectanglePartition.atom J D c.2
  have hcover : ∀ x∈I, ∀ y∈J, ∃ j : Q, x∈C j ∧ y∈D j := by
    intro x hx y hy
    obtain ⟨P,hP,hxP,hyP⟩ := hQ x hx y hy
    exact ⟨⟨P,hP⟩,hxP,hyP⟩
  have hS (c : Finset Q × Finset Q) : MeasurableSet (S c) :=
    RectanglePartition.atom_measurable I C c.1 hI.isClosed.measurableSet
      (fun _ => measurableSet_Ioo)
  have hT (c : Finset Q × Finset Q) : MeasurableSet (T c) :=
    RectanglePartition.atom_measurable J D c.2 hJ.isClosed.measurableSet
      (fun _ => measurableSet_Ioo)
  have hcell : ∀ c : Finset Q × Finset Q,
      ∃ A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ),
        KernelAssembly.Realizes (μ:=μ) (PolynomialFeatures.rectangle f (S c) (T c)) A ∧
        Nonempty (Approximation (μ:=μ) (PolynomialFeatures.rectangle f (S c) (T c)) A) := by
    intro c
    by_cases hs : (S c).Nonempty
    · by_cases ht : (T c).Nonempty
      · obtain ⟨P,hSP,hTP⟩ := RectanglePartition.cell_subordinate I J C D hcover c.1 c.2 hs ht
        have hBS : S c⊆Set.Icc (P.val.a-P.val.r) (P.val.a+P.val.r) :=
          hSP.trans Set.Ioo_subset_Icc_self
        have hBT : T c⊆Set.Icc (P.val.b-P.val.r) (P.val.b+P.val.r) :=
          hTP.trans Set.Ioo_subset_Icc_self
        refine ⟨PolynomialFeatures.operator (μ:=μ) (S c) (T c) (hS c) (hT c)
          P.val.a P.val.b P.val.r hBS hBT P.val.p,?_,?_⟩
        · exact ⟨PolynomialFeatures.integral_action f P.val.p P.val.a P.val.b P.val.R
              P.val.analytic P.val.r P.val.small (S c) (T c) (hS c) (hT c) hBS hBT,
            PolynomialFeatures.diagonal_integrable f P.val.p P.val.a P.val.b P.val.R
              P.val.analytic P.val.r P.val.small (S c) (T c) (hS c) (hT c) hBS hBT,
            PolynomialFeatures.trace_diagonal f P.val.p P.val.a P.val.b P.val.R
              P.val.analytic P.val.r P.val.small (S c) (T c) (hS c) (hT c) hBS hBT⟩
        · exact ⟨polynomial f P.val.p P.val.a P.val.b P.val.R P.val.analytic
            P.val.r P.val.small (S c) (T c) (hS c) (hT c) hBS hBT⟩
      · have htempty : T c=∅ := Set.not_nonempty_iff_eq_empty.mp ht
        have he : PolynomialFeatures.rectangle f (S c) (T c)=(fun _ _ => 0) := by
          funext x y
          simp [PolynomialFeatures.rectangle,htempty]
        exact ⟨0,he.symm ▸ KernelAssembly.realizes_zero,he.symm ▸ ⟨zero⟩⟩
    · have hsempty : S c=∅ := Set.not_nonempty_iff_eq_empty.mp hs
      have he : PolynomialFeatures.rectangle f (S c) (T c)=(fun _ _ => 0) := by
        funext x y
        simp [PolynomialFeatures.rectangle,hsempty]
      exact ⟨0,he.symm ▸ KernelAssembly.realizes_zero,he.symm ▸ ⟨zero⟩⟩
  choose A hA hq using hcell
  let q : ∀ c, Approximation (μ:=μ) (PolynomialFeatures.rectangle f (S c) (T c)) (A c) :=
    fun c => Classical.choice (hq c)
  have hsum := KernelAssembly.realizes_sum
    (fun c => PolynomialFeatures.rectangle f (S c) (T c)) A hA
  have he : (fun x y => ∑ c : Finset Q × Finset Q,
      PolynomialFeatures.rectangle f (S c) (T c) x y)=PolynomialFeatures.rectangle f I J := by
    funext x y
    rw [Fintype.sum_prod_type]
    exact RectanglePartition.sum_rectangles I J C D f x y
  rw [he] at hsum
  refine ⟨∑ c, A c,hsum,?_⟩
  have hc := sum (fun c => PolynomialFeatures.rectangle f (S c) (T c)) A q
  rw [he] at hc
  exact ⟨hc⟩

/-- General compact real-analytic kernels admit nuclear integral operators
with every positive trace-cycle identity. All finite approximation data
are constructed from analytic patches and a measurable finite partition. -/
theorem compact_kernel_cycles
    (f : ℝ × ℝ → ℂ) (I J : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J)
    (hf : ∀ z∈I ×ˢ J, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ),
      KernelAssembly.Realizes (μ:=μ) (PolynomialFeatures.rectangle f I J) A ∧
      ∀ n : ℕ, Integrable (fun x => FiniteCycles.iterate μ
        (PolynomialFeatures.rectangle f I J) n x x) μ ∧
        trace (positivePower A n)=∫ x, FiniteCycles.iterate μ
          (PolynomialFeatures.rectangle f I J) n x x ∂μ := by
  obtain ⟨A,hA,⟨q⟩⟩ := compact_kernel_approximation (μ:=μ) f I J hI hJ hf
  exact ⟨A,hA,q.cycles⟩

/-- On a compact real set with restricted Lebesgue measure, every positive
trace power uses the original uncut kernel and an integrable cycle. -/
theorem restricted_kernel_cycles (f : ℝ × ℝ → ℂ) (I : Set ℝ)
    (hI : IsCompact I) (hf : ∀ z∈I ×ˢ I, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 (volume.restrict I)) (Lp ℂ 2 (volume.restrict I)),
      KernelAssembly.Realizes (μ:=volume.restrict I) (fun x y => f (x,y)) A ∧
      ∀ n : ℕ, Integrable (fun x => FiniteCycles.iterate (volume.restrict I)
        (fun x y => f (x,y)) n x x) (volume.restrict I) ∧
        trace (positivePower A n)=∫ x, FiniteCycles.iterate (volume.restrict I)
          (fun x y => f (x,y)) n x x ∂volume.restrict I := by
  letI : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr hI.measure_lt_top.ne
  obtain ⟨A,hA,hcycles⟩ := compact_kernel_cycles (μ:=volume.restrict I) f I I hI hI hf
  have hmem : ∀ᵐ x ∂volume.restrict I, x∈I := ae_restrict_mem hI.isClosed.measurableSet
  have he (x : ℝ) (hx : x∈I) (y : ℝ) (hy : y∈I) :
      PolynomialFeatures.rectangle f I I x y=f (x,y) := by
    simp [PolynomialFeatures.rectangle,hx,hy]
  have hdiag : (fun x => PolynomialFeatures.rectangle f I I x x)=ᵐ[volume.restrict I]
      (fun x => f (x,x)) := by
    filter_upwards [hmem] with x hx
    exact he x hx x hx
  refine ⟨A,?_,?_⟩
  · refine ⟨?_,hA.diagonal.congr hdiag,hA.trace_eq.trans (integral_congr_ae hdiag)⟩
    intro u
    filter_upwards [hmem,hA.action u] with x hx hu
    have hei : (fun y => PolynomialFeatures.rectangle f I I x y*u y)=ᵐ[volume.restrict I]
        (fun y => f (x,y)*u y) := by
      filter_upwards [hmem] with y hy
      rw [he x hx y hy]
    exact ⟨hu.1.congr hei,hu.2.trans (integral_congr_ae hei)⟩
  · intro n
    have hn : (fun x => FiniteCycles.iterate (volume.restrict I)
        (PolynomialFeatures.rectangle f I I) n x x)=ᵐ[volume.restrict I]
        (fun x => FiniteCycles.iterate (volume.restrict I) (fun x y => f (x,y)) n x x) := by
      filter_upwards [hmem] with x hx
      exact KernelLimits.iterate_congr_on _ _ I hmem he n x hx x hx
    exact ⟨(hcycles n).1.congr hn,(hcycles n).2.trans (integral_congr_ae hn)⟩
omit [IsFiniteMeasure μ] in
/-- The normalized logarithm is the cycle-integral series whenever
all trace-cycle identities hold. Its domain is the operator-norm disk. -/
theorem log_of_cycles (A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ)) (K : ℝ → ℝ → ℂ)
    (hcycles : ∀ n, trace (positivePower A n)=∫ x, FiniteCycles.iterate μ K n x x ∂μ)
    (z : ℂ) :
    normalizedLog A z=∑' n : ℕ, (-1 : ℂ)^(n+2)*z^(n+1)*
      (∫ x, FiniteCycles.iterate μ K n x x ∂μ)/(n+1:ℂ) := by
  rw [normalizedLog_series]
  exact tsum_congr (fun n => by rw [hcycles n])

/-- Exponentiating the cycle series gives the Fredholm
determinant on its operator-norm disk, without a principal-log branch. -/
theorem compact_kernel_log
    (f : ℝ × ℝ → ℂ) (I J : Set ℝ) (hI : IsCompact I) (hJ : IsCompact J)
    (hf : ∀ z∈I ×ˢ J, AnalyticAt ℝ f z) :
    ∃ A : NuclearMap (Lp ℂ 2 μ) (Lp ℂ 2 μ),
      KernelAssembly.Realizes (μ:=μ) (PolynomialFeatures.rectangle f I J) A ∧
      (∀ n : ℕ, Integrable (fun x => FiniteCycles.iterate μ
        (PolynomialFeatures.rectangle f I J) n x x) μ ∧
        trace (positivePower A n)=∫ x, FiniteCycles.iterate μ
          (PolynomialFeatures.rectangle f I J) n x x ∂μ) ∧
      ∀ z : ℂ, ‖z‖*‖A.toContinuousLinearMap‖<1 →
        Complex.exp (∑' n : ℕ, (-1 : ℂ)^(n+2)*z^(n+1)*
          (∫ x, FiniteCycles.iterate μ (PolynomialFeatures.rectangle f I J) n x x ∂μ)/
            (n+1:ℂ))=fredholmDet A z := by
  obtain ⟨A,hA,hcycles⟩ := compact_kernel_cycles (μ:=μ) f I J hI hJ hf
  refine ⟨A,hA,hcycles,?_⟩
  intro z hz
  rw [←log_of_cycles A (PolynomialFeatures.rectangle f I J) (fun n => (hcycles n).2)]
  exact exp_normalizedLog_eq_fredholmDet A z hz
end GapLaw.IntegralKernel.CycleApproximation
