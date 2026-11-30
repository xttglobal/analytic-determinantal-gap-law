/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Nuclear.Ideal
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Finite-rank Hilbert trace and fixed compression

Source: Simon, *Trace Ideals and Their Applications*, second edition,
Chapters 2–3. The trace is taken on the finite-dimensional range.
A fixed finite compression supplies continuity in operator norm; its
contractivity on presentation terms supplies the nuclear gauge estimate.
-/
noncomputable section
open scoped Topology InnerProductSpace BigOperators
open Filter
namespace Foundations.HilbertTrace
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

abbrev IsFiniteRank (A : H →L[ℂ] K) : Prop :=
  FiniteDimensional ℂ (LinearMap.range A.toLinearMap)

/-- The singleton presentation includes both zero arguments. -/
def singletonSeries (φ : H →L[ℂ] ℂ) (v : K) : NuclearSeries H K where
  functional n := if n = 0 then φ else 0
  vector n := if n = 0 then v else 0
  summable_mass := by
    have he : (fun n : ℕ => ‖if n = 0 then φ else 0‖ * ‖if n = 0 then v else 0‖) =
        (fun n => if n = 0 then ‖φ‖ * ‖v‖ else 0) := by
      ext n; split_ifs <;> simp
    rw [he]
    exact (hasSum_ite_eq (0 : ℕ) (‖φ‖ * ‖v‖)).summable

theorem singletonSeries_operator (φ : H →L[ℂ] ℂ) (v : K) :
    (singletonSeries φ v).operator = φ.smulRight v := by
  have he : (singletonSeries φ v).term = fun n : ℕ => if n = 0 then φ.smulRight v else 0 := by
    ext n x
    by_cases hn : n = 0 <;> simp [NuclearSeries.term,singletonSeries,hn]
  simp [NuclearSeries.operator,he]

theorem singletonSeries_mass (φ : H →L[ℂ] ℂ) (v : K) :
    (singletonSeries φ v).mass = ‖φ‖ * ‖v‖ := by
  unfold NuclearSeries.mass
  have he : (fun n => ‖(singletonSeries φ v).functional n‖ * ‖(singletonSeries φ v).vector n‖) =
      (fun n : ℕ => if n = 0 then ‖φ‖ * ‖v‖ else 0) := by
    ext n; by_cases hn : n = 0 <;> simp [singletonSeries,hn]
  rw [he]; simp

def nuclearRankOne (φ : H →L[ℂ] ℂ) (v : K) : NuclearMap H K :=
  ⟨φ.smulRight v, singletonSeries φ v, singletonSeries_operator φ v⟩

@[simp] theorem nuclearRankOne_toContinuousLinearMap (φ : H →L[ℂ] ℂ) (v : K) :
    (nuclearRankOne φ v).toContinuousLinearMap = φ.smulRight v := rfl

theorem norm_nuclearRankOne (φ : H →L[ℂ] ℂ) (v : K) :
    ‖nuclearRankOne φ v‖ = ‖φ‖ * ‖v‖ := by
  apply le_antisymm
  · change nuclearGauge (φ.smulRight v) ≤ _
    rw [← singletonSeries_operator φ v]
    exact (nuclearGauge_le_mass _).trans_eq (singletonSeries_mass φ v)
  · simpa [ContinuousLinearMap.norm_smulRight_apply] using
      norm_le_nuclearGauge (nuclearRankOne φ v).nuclear

/-- Algebraic trace on the finite range, not on the ambient space. -/
def finiteTrace (A : H →L[ℂ] H) (hA : IsFiniteRank A) : ℂ :=
  letI := hA
  LinearMap.trace ℂ (LinearMap.range A.toLinearMap)
    (A.toLinearMap.rangeRestrict.domRestrict (LinearMap.range A.toLinearMap))

/-- Fixed finite compression is a bounded linear functional on operators. -/
def compressionTrace (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  ∑ j : Fin (Module.finrank ℂ S),
    (innerSL ℂ ((stdOrthonormalBasis ℂ S j : S) : H)).comp
      (ContinuousLinearMap.apply ℂ H ((stdOrthonormalBasis ℂ S j : S) : H))

theorem compressionTrace_apply (S : Submodule ℂ H) [FiniteDimensional ℂ S] (A : H →L[ℂ] H) :
    compressionTrace S A = LinearMap.trace ℂ S
      ((S.orthogonalProjectionOnto.comp (A.comp S.subtypeL)).toLinearMap) := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ S)]
  simp only [compressionTrace,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,innerSL_apply_apply,ContinuousLinearMap.coe_coe,
    Submodule.subtypeL_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _).symm

/-- The dimension bound concerns a fixed compression in operator norm only. -/
theorem norm_compressionTrace_apply_le (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (A : H →L[ℂ] H) : ‖compressionTrace S A‖ ≤ (Module.finrank ℂ S : ℝ) * ‖A‖ := by
  simp only [compressionTrace,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,innerSL_apply_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin (Module.finrank ℂ S), ‖A‖ := by
      apply Finset.sum_le_sum
      intro j _
      have hn : ‖((stdOrthonormalBasis ℂ S j : S) : H)‖ = 1 :=
        (stdOrthonormalBasis ℂ S).orthonormal.norm_eq_one j
      exact (norm_inner_le_norm _ _).trans (by simpa [hn] using (A.le_opNorm ((stdOrthonormalBasis ℂ S j : S) : H)))
    _ = _ := by simp

/-- Containment of the whole range gives consistency with finite compression. -/
theorem finiteTrace_eq_compressionTrace (A : H →L[ℂ] H) (hA : IsFiniteRank A)
    (S : Submodule ℂ H) [FiniteDimensional ℂ S] (hS : LinearMap.range A.toLinearMap ≤ S) :
    finiteTrace A hA = compressionTrace S A := by
  letI := hA
  let f : LinearMap.range A.toLinearMap →ₗ[ℂ] S := Submodule.inclusion hS
  let g : S →ₗ[ℂ] LinearMap.range A.toLinearMap := A.toLinearMap.rangeRestrict.domRestrict S
  have hleft : g.comp f = A.toLinearMap.rangeRestrict.domRestrict (LinearMap.range A.toLinearMap) := by
    ext x; rfl
  have hright : f.comp g = (S.orthogonalProjectionOnto.comp (A.comp S.subtypeL)).toLinearMap := by
    ext x
    change A x = (S.orthogonalProjectionOnto (A x) : H)
    exact (congrArg Subtype.val (S.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨A x,hS (LinearMap.mem_range_self A.toLinearMap x)⟩ : S))).symm
  rw [compressionTrace_apply,finiteTrace,← hleft,← hright]
  exact LinearMap.trace_comp_comm' f g

/-- Projection remains on every presentation vector. -/
theorem compressionTrace_smulRight (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (φ : H →L[ℂ] ℂ) (v : H) : compressionTrace S (φ.smulRight v) = φ (S.starProjection v) := by
  rw [compressionTrace_apply]
  have he : (S.orthogonalProjectionOnto.comp ((φ.smulRight v).comp S.subtypeL)).toLinearMap =
      (φ.comp S.subtypeL).toLinearMap.smulRight (S.orthogonalProjectionOnto v) := by
    ext x
    simp
  rw [he,LinearMap.trace_smulRight]
  rfl

theorem compression_term_bound (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (φ : H →L[ℂ] ℂ) (v : H) : ‖φ (S.starProjection v)‖ ≤ ‖φ‖ * ‖v‖ :=
  (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (S.norm_orthogonalProjectionOnto_apply_le v) (norm_nonneg _))

/-- Fixed compression bounds the trace by every representing mass. -/
theorem finiteTrace_norm_le_mass (A : H →L[ℂ] H) (hA : IsFiniteRank A)
    (p : NuclearSeries H H) (hp : p.operator = A) : ‖finiteTrace A hA‖ ≤ p.mass := by
  letI := hA
  let S := LinearMap.range A.toLinearMap
  rw [finiteTrace_eq_compressionTrace A hA S le_rfl,← hp,
    NuclearSeries.operator,(compressionTrace S).map_tsum p.summable_term]
  have hs : Summable (fun n => ‖compressionTrace S (p.term n)‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ p.summable_mass
    intro n
    rw [NuclearSeries.term,compressionTrace_smulRight]
    exact compression_term_bound S _ _
  apply (norm_tsum_le_tsum_norm hs).trans
  apply Summable.tsum_le_tsum _ hs p.summable_mass
  intro n
  rw [NuclearSeries.term,compressionTrace_smulRight]
  exact compression_term_bound S _ _

theorem finiteTrace_norm_le_gauge (A : H →L[ℂ] H) (hA : IsFiniteRank A) (hN : IsNuclear A) :
    ‖finiteTrace A hA‖ ≤ nuclearGauge A := by
  apply le_csInf (presentationMasses_nonempty hN)
  rintro a ⟨p,hp,rfl⟩
  exact finiteTrace_norm_le_mass A hA p hp

/-- Every finite-range Hilbert operator has a finite nuclear expansion. -/
theorem isNuclear_of_finiteRank (A : H →L[ℂ] K) (hA : IsFiniteRank A) : IsNuclear A := by
  letI := hA
  let R := LinearMap.range A.toLinearMap
  let q := stdOrthonormalBasis ℂ R
  let T : NuclearMap H K := ∑ j : Fin (Module.finrank ℂ R),
    nuclearRankOne ((innerSL ℂ (q j : K)).comp A) (q j : K)
  have he : T.toContinuousLinearMap = A := by
    ext x
    simp only [T,NuclearMap.toContinuousLinearMap_sum,nuclearRankOne_toContinuousLinearMap,
      ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply,innerSL_apply_apply]
    have hh := congrArg Subtype.val (q.sum_repr (⟨A x,LinearMap.mem_range_self A.toLinearMap x⟩ : R))
    simpa [OrthonormalBasis.repr_apply_apply] using hh
  exact he ▸ T.nuclear

theorem finiteRank_smulRight (φ : H →L[ℂ] ℂ) (v : K) : IsFiniteRank (φ.smulRight v) := by
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {v})
  rintro y ⟨x,rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))

theorem finiteTrace_smulRight (φ : H →L[ℂ] ℂ) (v : H) :
    finiteTrace (φ.smulRight v) (finiteRank_smulRight φ v) = φ v := by
  let S : Submodule ℂ H := Submodule.span ℂ {v}
  have hS : LinearMap.range (φ.smulRight v).toLinearMap ≤ S := by
    rintro y ⟨x,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  rw [finiteTrace_eq_compressionTrace _ _ S hS,compressionTrace_smulRight]
  rw [(S.starProjection_eq_self_iff).2 (Submodule.subset_span (Set.mem_singleton v))]

theorem finiteRank_zero : IsFiniteRank (0 : H →L[ℂ] K) := by
  change FiniteDimensional ℂ (LinearMap.range (0 : H →ₗ[ℂ] K))
  rw [LinearMap.range_zero]
  infer_instance

theorem finiteRank_add {A B : H →L[ℂ] K} (hA : IsFiniteRank A) (hB : IsFiniteRank B) :
    IsFiniteRank (A + B) := by
  letI := hA
  letI := hB
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le A.toLinearMap B.toLinearMap)

theorem finiteRank_smul {A : H →L[ℂ] K} (hA : IsFiniteRank A) (a : ℂ) : IsFiniteRank (a • A) := by
  letI := hA
  exact Submodule.finiteDimensional_of_le (LinearMap.range_smul_le_range A.toLinearMap a)

theorem finiteTrace_add (A B : H →L[ℂ] H) (hA : IsFiniteRank A) (hB : IsFiniteRank B) :
    finiteTrace (A + B) (finiteRank_add hA hB) = finiteTrace A hA + finiteTrace B hB := by
  letI := hA
  letI := hB
  let S := LinearMap.range A.toLinearMap ⊔ LinearMap.range B.toLinearMap
  rw [finiteTrace_eq_compressionTrace (A+B) _ S (LinearMap.range_add_le _ _),
    finiteTrace_eq_compressionTrace A hA S le_sup_left,
    finiteTrace_eq_compressionTrace B hB S le_sup_right,map_add]

theorem finiteTrace_smul (A : H →L[ℂ] H) (hA : IsFiniteRank A) (a : ℂ) :
    finiteTrace (a • A) (finiteRank_smul hA a) = a * finiteTrace A hA := by
  letI := hA
  let S := LinearMap.range A.toLinearMap
  rw [finiteTrace_eq_compressionTrace (a • A) _ S (LinearMap.range_smul_le_range _ _),
    finiteTrace_eq_compressionTrace A hA S le_rfl,map_smul,smul_eq_mul]

theorem finiteTrace_zero : finiteTrace (0 : H →L[ℂ] H) finiteRank_zero = 0 := by
  rw [finiteTrace_eq_compressionTrace _ _ (⊥ : Submodule ℂ H) (by simp),map_zero]

end Foundations.HilbertTrace
