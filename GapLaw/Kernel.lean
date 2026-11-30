/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.CycleCube
import GapLaw.IntegralKernel.EndpointPhysicalExists
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import GapLaw.IntegralKernel.AffineFredholm
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace GapLaw
open GapLaw.IntegralKernel Foundations Foundations.Fredholm

abbrev Kernel := ℝ × ℝ → ℂ

/-- All regularity and symmetry conditions are on the open square. The compact
nuclear realizations follow from this analyticity (see compactDet_realized). -/
structure AnalyticHermitian (U : Set ℝ) (K : Kernel) : Prop where
  analytic : AnalyticOnNhd ℝ K (U ×ˢ U)
  hermitian : ∀ x ∈ U, ∀ y ∈ U, K (y,x) = conj (K (x,y))
  diagonal_pos : ∀ x ∈ U, 0 < (K (x,x)).re

def phase (χ : ℝ → ℝ) (x : ℝ) : ℂ := Complex.exp (Complex.I * (χ x : ℂ))

def gauge (χ : ℝ → ℝ) (K : Kernel) (z : ℝ × ℝ) : ℂ :=
  phase χ z.1 * (phase χ z.2)⁻¹ * K z

def transpose (K : Kernel) (z : ℝ × ℝ) : ℂ := K (z.2,z.1)

/-- Transposition on the square equals complex conjugation for Hermitian kernels. -/
def EquivalentOn (U : Set ℝ) (K L : Kernel) : Prop :=
  ∃ χ : ℝ → ℝ, AnalyticOnNhd ℝ χ U ∧
    (EqOn K (gauge χ L) (U ×ˢ U) ∨ EqOn K (gauge χ (transpose L)) (U ×ˢ U))

theorem analytic_gauge {U : Set ℝ} {K : Kernel} {χ : ℝ → ℝ}
    (hχ : AnalyticOnNhd ℝ χ U) (hK : AnalyticOnNhd ℝ K (U ×ˢ U)) :
    AnalyticOnNhd ℝ (gauge χ K) (U ×ˢ U) := by
  intro z hz
  have hp (x : ℝ) (hx : x ∈ U) : AnalyticAt ℝ (phase χ) x := by
    apply (analyticAt_cexp.restrictScalars).comp
    exact analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hχ x hx))
  exact (((hp z.1 hz.1).comp analyticAt_fst).mul
    (((hp z.2 hz.2).comp analyticAt_snd).inv (Complex.exp_ne_zero _))).mul (hK z hz)

theorem extend_gauge {U : Set ℝ} {K L : Kernel} {χ : ℝ → ℝ} {a : ℝ}
    (hU : IsPreconnected U) (ha : a ∈ U) (hχ : AnalyticOnNhd ℝ χ U)
    (hK : AnalyticOnNhd ℝ K (U ×ˢ U)) (hL : AnalyticOnNhd ℝ L (U ×ˢ U))
    (hg : K =ᶠ[𝓝 (a,a)] gauge χ L) : EqOn K (gauge χ L) (U ×ˢ U) :=
  hK.eqOn_of_preconnected_of_eventuallyEq (analytic_gauge hχ hL)
    (hU.prod hU) ⟨ha,ha⟩ hg

def principal {n : ℕ} (K : Kernel) (x : Fin n → ℝ) : ℂ :=
  Matrix.det (Matrix.of fun i j => K (x i,x j))

theorem principal_gauge {n : ℕ} (χ : ℝ → ℝ) (K : Kernel) (x : Fin n → ℝ) :
    principal (gauge χ K) x = principal K x := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i j => K (x i,x j))
  let d : Fin n → ℂ := fun i => phase χ (x i)
  have hd : ∀ i, d i ≠ 0 := fun _ => Complex.exp_ne_zero _
  have h : principal (gauge χ K) x =
      (Matrix.of fun i j => d i * ((Matrix.of fun k l => (d l)⁻¹ * A k l) i j)).det := by
    unfold principal gauge
    congr 1
    ext i j
    exact mul_assoc _ _ _
  rw [h, Matrix.det_mul_column, Matrix.det_mul_row, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [hd, principal, A]

theorem principal_transpose {n : ℕ} (K : Kernel) (x : Fin n → ℝ) :
    principal (transpose K) x = principal K x :=
  Matrix.det_transpose (Matrix.of (fun i j => K (x i,x j)))

theorem principal_congr {U : Set ℝ} {K L : Kernel} (he : EqOn K L (U ×ˢ U))
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ U) : principal K x = principal L x := by
  unfold principal
  congr 1
  ext i j
  exact he ⟨hx i,hx j⟩

theorem EquivalentOn.principal_eq {U : Set ℝ} {K L : Kernel} (he : EquivalentOn U K L)
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ U) : principal K x = principal L x := by
  obtain ⟨χ,_,hd | ht⟩ := he
  · exact (principal_congr hd hx).trans (principal_gauge χ L x)
  · exact (principal_congr ht hx).trans
      ((principal_gauge χ (transpose L) x).trans (principal_transpose L x))

/-- Coupling convention is det(1-κ K). The equality with the operator determinant
is proved below, with the nuclear operator constructed on Lebesgue L². -/
def compactDet (K : Kernel) (B : Set ℝ) (κ : ℂ) : ℂ :=
  ∑' n : ℕ, (-κ)^n / (n.factorial : ℂ) *
    ∫ x : Fin n → ℝ in Set.univ.pi (fun _ => B), principal K x

theorem compactDet_realized (K : Kernel) {B : Set ℝ} (hB : IsCompact B)
    (hK : AnalyticOnNhd ℝ K (B ×ˢ B)) :
    ∃ A : NuclearMap (Lp ℂ 2 (volume.restrict B)) (Lp ℂ 2 (volume.restrict B)),
      KernelAssembly.Realizes (μ := volume.restrict B) (fun x y => K (x,y)) A ∧
      ∀ κ : ℂ, compactDet K B κ = fredholmDet A (-κ) := by
  obtain ⟨A,hA,_,hs⟩ := KernelMinors.compact_lebesgue_minor_series K B hB hK
  exact ⟨A,hA,fun κ => (hs (-κ)).tsum_eq⟩

theorem EquivalentOn.det_eq {U : Set ℝ} {K L : Kernel} (he : EquivalentOn U K L)
    {B : Set ℝ} (hB : MeasurableSet B) (hBU : B ⊆ U) (κ : ℂ) :
    compactDet K B κ = compactDet L B κ := by
  unfold compactDet
  apply tsum_congr
  intro n
  congr 1
  apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => hB)
  intro x hx
  exact he.principal_eq (fun i => hBU (hx i (Set.mem_univ i)))

def ShortData (U : Set ℝ) (K L : Kernel) (κ : ℝ) : Prop :=
  ∀ a ∈ U, ∃ δ > (0 : ℝ), ∀ t, 0 < t → t < δ →
    Icc a (a+t) ⊆ U ∧ compactDet K (Icc a (a+t)) κ = compactDet L (Icc a (a+t)) κ

theorem EquivalentOn.shortData {U : Set ℝ} {K L : Kernel} (he : EquivalentOn U K L)
    (hU : IsOpen U) (κ : ℝ) : ShortData U K L κ := by
  intro a ha
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨δ,hδ,?_⟩
  intro t _ ht
  have hsub : Icc a (a+t) ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  exact ⟨hsub,he.det_eq measurableSet_Icc hsub κ⟩

end GapLaw




namespace GapLaw
open Set Filter MeasureTheory GapLaw.IntegralKernel
open scoped Topology BigOperators

/-- The factorial moment of a count divided by n!, in the kernel description. -/
def minorMass (K : Kernel) (B : Set ℝ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∫ x : Fin n → ℝ in univ.pi (fun _ => B), principal K x

theorem compactDet_series (K : Kernel) (B : Set ℝ) (κ : ℂ) :
    compactDet K B κ = ∑' n : ℕ, (-κ)^n * minorMass K B n := by
  simp only [compactDet,minorMass,div_eq_mul_inv,mul_assoc]

theorem summable_minorMass {K : Kernel} {B : Set ℝ} (hc : IsCompact B)
    (ha : AnalyticOnNhd ℝ K (B ×ˢ B)) : Summable (minorMass K B) := by
  obtain ⟨_,_,_,hs⟩ := KernelMinors.compact_lebesgue_minor_series K B hc ha
  change Summable (fun n => minorMass K B n)
  simpa [minorMass, principal] using (hs 1).summable

theorem minorMass_open_closed (K : Kernel) (a b : ℝ) (n : ℕ) :
    minorMass K (Ioo a b) n = minorMass K (Icc a b) n := by
  unfold minorMass
  congr 1
  apply setIntegral_congr_set
  simpa only [volume_pi] using
    (Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (s := univ) (f := fun _ => a) (g := fun _ => b))

/-- Locally finite simple configurations, as subsets of the interval. -/
structure Configuration (U : Set ℝ) where
  points : Set ℝ
  within_domain : points ⊆ U
  finite_compact : ∀ B ⊆ U, IsCompact B → (points ∩ B).Finite

def avoid {U : Set ℝ} (B : Set ℝ) : Set (Configuration U) :=
  {x | x.points ∩ B = ∅}

def avoidEvents (U : Set ℝ) : Set (Set (Configuration U)) :=
  {s | ∃ B ⊆ U, IsCompact B ∧ s = avoid B}

/-- The avoidance σ-algebra of simple locally finite configurations. -/
instance (U : Set ℝ) : MeasurableSpace (Configuration U) :=
  MeasurableSpace.generateFrom (avoidEvents U)

theorem measurable_avoid {U B : Set ℝ} (hBU : B ⊆ U) (hB : IsCompact B) :
    MeasurableSet (avoid (U := U) B) :=
  MeasurableSpace.measurableSet_generateFrom ⟨B,hBU,hB,rfl⟩

theorem avoid_piSystem (U : Set ℝ) : IsPiSystem (avoidEvents U) := by
  rintro s ⟨B,hB,hBc,rfl⟩ t ⟨C,hC,hCc,rfl⟩ _
  refine ⟨B ∪ C,union_subset hB hC,hBc.union hCc,?_⟩
  ext x
  simp [avoid,inter_union_distrib_left]

theorem law_eq_of_avoid {U : Set ℝ} {μ ν : Measure (Configuration U)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : ∀ B ⊆ U, IsCompact B → μ (avoid B) = ν (avoid B)) : μ = ν := by
  apply MeasureTheory.ext_of_generate_finite (avoidEvents U) rfl (avoid_piSystem U) _ (by simp)
  rintro _ ⟨B,hB,hc,rfl⟩
  exact he B hB hc

def count {U : Set ℝ} (B : Set ℝ) (x : Configuration U) : ℕ :=
  (x.points ∩ B).ncard

def chooseCount {U : Set ℝ} (B : Set ℝ) (n : ℕ) (x : Configuration U) : ℝ :=
  ((count B x).choose n : ℝ)

/-- The usual DPP factorial-moment identity, restricted to powers of B. -/
def CountMoments {U : Set ℝ} (μ : Measure (Configuration U)) (K : Kernel) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → IsCompact (closure B) → closure B ⊆ U →
    ∀ n, Integrable (chooseCount (U := U) B n) μ ∧
      ((∫ x, chooseCount B n x ∂μ : ℝ) : ℂ) = minorMass K B n

def emptyAfterThinning {U : Set ℝ} (μ : Measure (Configuration U))
    (B : Set ℝ) (κ : ℝ) : ℝ := ∫ x, (1-κ)^(count B x) ∂μ

theorem binomial_tsum (N : ℕ) (q : ℝ) :
    ∑' n : ℕ, q^n * (N.choose n : ℝ) = (1+q)^N := by
  rw [add_comm 1 q,add_pow]
  simp only [one_pow,mul_one]
  apply HasSum.tsum_eq
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have : N < n := by simpa [Finset.mem_range] using hn
  simp [Nat.choose_eq_zero_of_lt this]

theorem thinning_of_moments {U B : Set ℝ} {K : Kernel} {μ : Measure (Configuration U)}
    (hμ : CountMoments μ K) (hB : MeasurableSet B) (hc : IsCompact (closure B))
    (hU : closure B ⊆ U) (hs : Summable (minorMass K B))
    {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) :
    (emptyAfterThinning μ B κ : ℂ) = compactDet K B κ := by
  have hm := hμ B hB hc hU
  let F (n : ℕ) (x : Configuration U) : ℝ := (-κ)^n * chooseCount B n x
  have hint (n : ℕ) : Integrable (F n) μ := (hm n).1.const_mul _
  have hmass : Summable (fun n => ∫ x, chooseCount B n x ∂μ) := by
    apply Complex.summable_ofReal.mp
    exact hs.congr fun n => (hm n).2.symm
  have hn (n : ℕ) : ∫ x, ‖F n x‖ ∂μ = κ^n * ∫ x, chooseCount B n x ∂μ := by
    simp [F,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hκ₀,chooseCount,integral_const_mul]
  have hsum : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _ hmass
    intro n
    rw [hn]
    exact mul_le_of_le_one_left (integral_nonneg fun _ => Nat.cast_nonneg _) (pow_le_one₀ hκ₀ hκ₁)
  have he := integral_tsum_of_summable_integral_norm hint hsum
  have hpoint (x : Configuration U) : ∑' n, F n x = (1-κ)^(count B x) := by
    simpa [F,chooseCount,sub_eq_add_neg] using binomial_tsum (count B x) (-κ)
  unfold emptyAfterThinning
  simp_rw [← hpoint]
  rw [← he,Complex.ofReal_tsum,compactDet_series]
  apply tsum_congr
  intro n
  simp only [F,integral_const_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,(hm n).2]

theorem emptyAfterThinning_one {U B : Set ℝ} {μ : Measure (Configuration U)}
    (hB : IsCompact B) (hBU : B ⊆ U) : emptyAfterThinning μ B 1 = μ.real (avoid B) := by
  classical
  have he (x : Configuration U) :
      ((1:ℝ)-1)^(count B x) = (avoid B).indicator (1 : Configuration U → ℝ) x := by
    by_cases h : x ∈ avoid B
    · have hzero : count B x = 0 := (Set.ncard_eq_zero (x.finite_compact B hBU hB)).2 h
      simp [hzero,h]
    · have hne : count B x ≠ 0 := fun hh => h ((Set.ncard_eq_zero (x.finite_compact B hBU hB)).1 hh)
      simp [hne,h]
  simp only [emptyAfterThinning,he,integral_indicator_one (measurable_avoid hBU hB)]

theorem law_eq_of_equivalent {U : Set ℝ} {K L : Kernel}
    {μ ν : Measure (Configuration U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hK : AnalyticOnNhd ℝ K (U ×ˢ U)) (hL : AnalyticOnNhd ℝ L (U ×ˢ U))
    (hμ : CountMoments μ K) (hν : CountMoments ν L) (he : EquivalentOn U K L) : μ = ν := by
  apply law_eq_of_avoid
  intro B hBU hc
  have step {T : Kernel} {η : Measure (Configuration U)} (hT : AnalyticOnNhd ℝ T (U ×ˢ U))
      (hη : CountMoments η T) : (η.real (avoid B) : ℂ) = compactDet T B 1 := by
    simpa [emptyAfterThinning_one hc hBU] using
      thinning_of_moments hη hc.isClosed.measurableSet (by simpa [hc.isClosed.closure_eq])
        (by simpa [hc.isClosed.closure_eq] using hBU)
        (summable_minorMass hc (hT.mono (Set.prod_mono hBU hBU))) zero_le_one (le_refl (1:ℝ))
  have heq := (step hK hμ).trans ((he.det_eq hc.isClosed.measurableSet hBU 1).trans (step hL hν).symm)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp (Complex.ofReal_injective heq)

end GapLaw


namespace GapLaw
open Set Filter MeasureTheory GapLaw.IntegralKernel
open scoped Topology BigOperators
open Foundations Foundations.HilbertTrace Foundations.Fredholm

theorem thinning_interval {U : Set ℝ} {K : Kernel} {μ : Measure (Configuration U)}
    (hμ : CountMoments μ K) (hK : AnalyticOnNhd ℝ K (U ×ˢ U))
    {a b κ : ℝ} (hab : a < b) (hsub : Icc a b ⊆ U) (h₀ : 0 ≤ κ) (h₁ : κ ≤ 1) :
    (emptyAfterThinning μ (Ioo a b) κ : ℂ) = compactDet K (Icc a b) κ := by
  have hc := closure_Ioo hab.ne
  have hs := summable_minorMass isCompact_Icc (hK.mono (Set.prod_mono hsub hsub))
  have ho := hs.congr fun n => (minorMass_open_closed K a b n).symm
  rw [thinning_of_moments hμ measurableSet_Ioo (hc ▸ isCompact_Icc) (hc ▸ hsub) ho h₀ h₁,
      compactDet_series,compactDet_series]
  simp_rw [minorMass_open_closed]

/-- Open-interval observations in probability language. -/
def SameObservations {U : Set ℝ} (μ ν : Measure (Configuration U)) (κ : ℝ) : Prop :=
  ∀ a ∈ U, ∃ δ > (0:ℝ), ∀ t, 0<t → t<δ → Icc a (a+t) ⊆ U ∧
    emptyAfterThinning μ (Ioo a (a+t)) κ = emptyAfterThinning ν (Ioo a (a+t)) κ

theorem observations_iff_shortData {U : Set ℝ} {K L : Kernel}
    {μ ν : Measure (Configuration U)} (hμ : CountMoments μ K) (hν : CountMoments ν L)
    (hK : AnalyticOnNhd ℝ K (U ×ˢ U)) (hL : AnalyticOnNhd ℝ L (U ×ˢ U))
    {κ : ℝ} (h₀ : 0 < κ) (h₁ : κ ≤ 1) :
    SameObservations μ ν κ ↔ ShortData U K L κ := by
  unfold SameObservations ShortData
  apply forall_congr' ; intro a
  apply forall_congr' ; intro _
  apply exists_congr ; intro δ
  apply and_congr_right ; intro _
  apply forall_congr' ; intro t
  apply forall_congr' ; intro ht
  apply forall_congr' ; intro _
  apply and_congr_right ; intro hsub
  rw [← thinning_interval hμ hK (lt_add_of_pos_right a ht) hsub h₀.le h₁,
      ← thinning_interval hν hL (lt_add_of_pos_right a ht) hsub h₀.le h₁]
  exact Complex.ofReal_inj.symm

/-- First variation alongside any differentiable family of nuclear operators.
The motion of the family only enters the second and higher coefficients. -/
theorem moving_slope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : ℝ → NuclearMap H H} (hB : DifferentiableAt ℝ B 0) (κ : ℝ) :
    HasDerivAt (fun t : ℝ => fredholmDet (B t) ((-κ*t : ℝ) : ℂ))
      ((-κ : ℝ) * trace (B 0)) 0 := by
  let g : NuclearMap H H → ℂ := fun A => fredholmDet A 1
  have hg : DifferentiableAt ℝ g 0 := NuclearAnalytic.fredholmDet_analyticAt_zero.restrictScalars.differentiableAt
  have ht : HasDerivAt (fun t : ℝ => -κ*t) (-κ) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul (-κ)
  have hmove : HasDerivAt (fun t : ℝ => (-κ*t) • B t) ((-κ) • B 0) 0 := by
    simpa [Pi.smul_def'] using ht.smul hB.hasDerivAt
  have hfix : HasDerivAt (fun t : ℝ => (-κ*t) • B 0) ((-κ) • B 0) 0 := by
    simpa using ht.smul_const (B 0)
  have hm := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hmove (by simp)
  have hf := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hfix (by simp)
  simp only [Function.comp_def,g,EndpointPhysical.fredholmDet_real_smul,one_mul] at hm hf
  have h0 : HasDerivAt (fun t : ℝ => fredholmDet (B 0) (t:ℂ)) (trace (B 0)) 0 :=
    HasDerivAt.comp_ofReal (by simpa using fredholmDet_hasDerivAt_zero (B 0))
  have hl := h0.scomp_of_eq 0 ht (by simp)
  have hr : HasDerivAt (fun t : ℝ => fredholmDet (B 0) ((-κ*t : ℝ) : ℂ))
      ((-κ : ℝ) * trace (B 0)) 0 := by
    simpa [Function.comp_def,Complex.real_smul] using hl
  rwa [hf.unique hr] at hm

theorem interval_slope {U : Set ℝ} {K : Kernel} (hU : IsOpen U)
    (hK : AnalyticOnNhd ℝ K (U ×ˢ U)) {a : ℝ} (ha : a ∈ U) (κ : ℝ) :
    HasDerivWithinAt (fun t : ℝ => compactDet K (Icc a (a+t)) κ)
      ((-κ : ℝ) * K (a,a)) (Ici 0) 0 := by
  obtain ⟨r,hr,B,hB,hR,_,_,hPhys⟩ :=
    EndpointPhysicalExists.physical_operator_family K a (hK (a,a) ⟨ha,ha⟩)
  let A (t : ℝ) := B (0,t)
  have haB : AnalyticAt ℝ A 0 := hB.comp_of_eq (analyticAt_const.prod analyticAt_id) (by simp)
  have htrace : trace (A 0) = K (a,a) := by
    have hh := (hR ((0:ℝ),0) (by simp)).trace_eq
    simpa [A,measureReal_def,Real.volume_Icc] using hh
  have slope := (moving_slope haB.differentiableAt κ).hasDerivWithinAt (s := Ici 0)
  rw [htrace] at slope
  apply slope.congr_of_eventuallyEq_of_mem _ (by simp)
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hr' : 0 < (r:ℝ) := hr
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hs hr'))] with t hpos ht
  have hp : 0 ≤ t := hpos
  have ht' : t < min s (r:ℝ) := ht
  have hzr : ‖((0:ℝ),t)‖ ≤ (r:ℝ) := by
    simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hp] using (lt_min_iff.mp ht').2.le
  have phys := hPhys (0,t) hzr hp
  have hi : Icc (a+(0,t).1) (a+(0,t).1+(0,t).2) = Icc a (a+t) := by simp
  rw [hi] at phys
  obtain ⟨At,hAt,hfd⟩ := phys
  have hsub : Icc a (a+t) ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2,(lt_min_iff.mp ht').1]
  obtain ⟨C,hC,he⟩ := compactDet_realized K isCompact_Icc (hK.mono (Set.prod_mono hsub hsub))
  have hCA : C = At := KernelUniqueness.unique _ _ _ hC hAt
  subst C
  simpa [A,Complex.ofReal_neg] using (he κ).trans (hfd κ)

theorem ShortData.diagonal_eq {U : Set ℝ} {K L : Kernel} {κ : ℝ} (he : ShortData U K L κ)
    (hκ : κ ≠ 0) (hU : IsOpen U) (hK : AnalyticOnNhd ℝ K (U ×ˢ U))
    (hL : AnalyticOnNhd ℝ L (U ×ˢ U)) {a : ℝ} (ha : a ∈ U) : K (a,a) = L (a,a) := by
  obtain ⟨δ,hδ,h⟩ := he a ha
  have hk := interval_slope hU hK ha κ
  have hl := interval_slope hU hL ha κ
  have heq : (fun t : ℝ => compactDet K (Icc a (a+t)) κ) =ᶠ[𝓝[Ioi 0] 0]
      (fun t : ℝ => compactDet L (Icc a (a+t)) κ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t hp ht
    exact (h t hp ht).2
  have hd := hl.mono Ioi_subset_Ici_self
  have hdK := hk.mono Ioi_subset_Ici_self
  have eq0 := tendsto_nhds_unique hdK.continuousWithinAt (hd.continuousWithinAt.congr' heq.symm)
  have H := hd.congr_of_eventuallyEq heq eq0
  have hh := (hk.mono Ioi_subset_Ici_self).derivWithin (uniqueDiffWithinAt_Ioi 0)
  have hh' := H.derivWithin (uniqueDiffWithinAt_Ioi 0)
  exact mul_left_cancel₀ (by exact_mod_cast neg_ne_zero.mpr hκ) (hh.symm.trans hh')

end GapLaw

namespace GapLaw
open GapLaw.IntegralKernel Foundations Foundations.Fredholm

/-- Every relatively compact measurable observation set has a nuclear
operator on its own Lebesgue L² space, with precisely the stated determinant. -/
theorem restrictedDet_realized (K : Kernel) {B : Set ℝ} (hm : MeasurableSet B)
    (hc : IsCompact (closure B)) (hK : AnalyticOnNhd ℝ K (closure B ×ˢ closure B)) :
    ∃ A : NuclearMap (Lp ℂ 2 (volume.restrict B)) (Lp ℂ 2 (volume.restrict B)),
      KernelAssembly.Realizes (μ := volume.restrict B) (fun x y => K (x,y)) A ∧
      ∀ κ : ℂ, compactDet K B κ = fredholmDet A (-κ) := by
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne
  obtain ⟨A,hA,_,hs⟩ := KernelMinors.compact_kernel_minor_series (μ := volume.restrict B)
    K (closure B) (closure B) hc hc hK
  have hm' : ∀ᵐ x ∂volume.restrict B, x ∈ closure B :=
    (ae_restrict_mem hm).mono fun _ hx => subset_closure hx
  have he (x : ℝ) (hx : x ∈ closure B) (y : ℝ) (hy : y ∈ closure B) :
      PolynomialFeatures.rectangle K (closure B) (closure B) x y = K (x,y) := by
    simp [PolynomialFeatures.rectangle,hx,hy]
  refine ⟨A,KernelUniqueness.congr_on _ _ (closure B) hm' he A hA,fun κ => ?_⟩
  apply HasSum.tsum_eq
  apply (hs (-κ)).congr_fun
  intro n
  have hmin := MinorLimits.minor_congr_on (ι := Fin n) _ _ (closure B) hm' he
  rw [integral_congr_ae hmin, ← Measure.restrict_pi_pi, ← volume_pi]
  rfl

/-- Signed term of the logarithmic Fredholm series on the rescaled
unit cube. The index n represents a cycle of length n+1. -/
def cycleTerm (K : Kernel) (a t : ℝ) (κ : ℂ) (n : ℕ) : ℂ :=
  -(κ * (t:ℂ))^(n+1) / (n+1:ℂ) *
    ∫ z : Fin (n+1) → ℝ in Set.univ.pi (fun _ => Icc (0:ℝ) 1),
      ∏ i, K (a+t*z i, a+t*Fin.snoc (α := fun _ => ℝ) (Fin.tail z) (z 0) i)

theorem short_cycle_series {U : Set ℝ} {K : Kernel} (hU : IsOpen U)
    (hK : AnalyticOnNhd ℝ K (U ×ˢ U)) {a : ℝ} (ha : a ∈ U) (κ : ℂ) :
    ∀ᶠ t in 𝓝[Ioi 0] (0:ℝ), Summable (fun n => ‖cycleTerm K a t κ n‖) ∧
      Complex.exp (∑' n, cycleTerm K a t κ n) = compactDet K (Icc a (a+t)) κ := by
  obtain ⟨r,hr,B,hB,hR,_,_,hPhys⟩ :=
    EndpointPhysicalExists.physical_operator_family K a (hK (a,a) ⟨ha,ha⟩)
  let A (t : ℝ) := B (0,t)
  have haB : AnalyticAt ℝ A 0 := hB.comp_of_eq (analyticAt_const.prod analyticAt_id) (by simp)
  have op := NuclearMap.toOperator.continuous.continuousAt.comp haB.continuousAt
  have hsc : ContinuousAt (fun t : ℝ => ‖-κ * (t:ℂ)‖) 0 := by fun_prop
  have hlt : ∀ᶠ (t : ℝ) in 𝓝 (0:ℝ), ‖-κ * (t:ℂ)‖ * ‖(A t).toContinuousLinearMap‖ < 1 :=
    (hsc.mul op.norm).eventually_lt (g := fun _ => (1 : ℝ)) continuousAt_const (by simp)
  obtain ⟨s,hs,hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hr' : 0 < (r:ℝ) := hr
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hlt,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hs hr'))] with t ht htOp hsmall
  have ht' : 0 < t := ht
  have hsmall' : t < min s (r:ℝ) := hsmall
  have hrad : ‖((0:ℝ),t)‖ ≤ (r:ℝ) := by
    simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht'.le] using (lt_min_iff.mp hsmall').2.le
  have hsub : Icc a (a+t) ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2,(lt_min_iff.mp hsmall').1]
  let g := fun w : ℝ × ℝ => K (a+t*w.1,a+t*w.2)
  have hmap (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : a+t*x ∈ U := hsub (by
    constructor <;> nlinarith [hx.1,hx.2])
  have hg : AnalyticOnNhd ℝ g (Icc (0:ℝ) 1 ×ˢ Icc 0 1) := by
    intro w hw
    exact (hK _ ⟨hmap _ hw.1,hmap _ hw.2⟩).comp
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_fst)).prod
       (analyticAt_const.add (analyticAt_const.mul analyticAt_snd)))
  obtain ⟨C,hC,htt⟩ := CycleCube.compact_lebesgue_product_cycles g _ isCompact_Icc hg
  have hReal : KernelAssembly.Realizes (μ := volume.restrict (Icc (0:ℝ) 1))
      (fun x y => g (x,y)) (A t) := by simpa [g,A] using hR (0,t) hrad
  have hCA := KernelUniqueness.unique _ _ _ hC hReal
  rw [hCA] at htt
  have hterm (n : ℕ) : logTerm (A t) n (-κ*(t:ℂ)) = cycleTerm K a t κ n := by
    rw [logTerm,(htt n).2]
    unfold cycleTerm g
    congr 1
    rw [neg_mul,neg_eq_neg_one_mul (κ*(t:ℂ)),mul_pow,pow_succ (-1:ℂ)]
    have hs' : (-1:ℂ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
    field_simp
    linear_combination -((κ * (t:ℂ)) ^ (n+1)) * hs'
  obtain ⟨D,hD,hd⟩ := compactDet_realized K isCompact_Icc (hK.mono (Set.prod_mono hsub hsub))
  have hFd := AffineFredholm.fredholm_affine K a t ht' (hK.mono (Set.prod_mono hsub hsub))
    D hD (A t) hReal (-κ)
  refine ⟨(summable_norm_logTerm (A t) _ htOp).congr (fun n => congrArg norm (hterm n)),?_⟩
  simp_rw [← hterm]
  exact (exp_normalizedLog_eq_fredholmDet (A t) _ htOp).trans (hFd.symm.trans (hd κ).symm)

end GapLaw
