/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GapLaw.IntegralKernel.Triangle
import GapLaw.LocalModel
import GapLaw.Cycles
import GapLaw.CycleAlgebra

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
namespace GapLaw

def sample (a t x y : ℝ) : ℝ × ℝ := (a+t*((x+y)/2),t*(x-y))

theorem endpoints_sample (a t x y : ℝ) : endpoints (sample a t x y) = (a+t*x,a+t*y) := by
  ext <;> simp [endpoints,sample] <;> ring

theorem samples_small {a : ℝ} {S : Set (ℝ × ℝ)} (hS : S ∈ 𝓝 (a,0)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, sample a t x y ∈ S := by
  let f := fun w : ℝ × ℝ => ((w.1+w.2)/2,w.1-w.2)
  have hc : Continuous f := by unfold f; fun_prop
  have hs : f ⁻¹' S ∈ 𝓝 (a,a) := hc.continuousAt.preimage_mem_nhds (by simpa [f] using hS)
  filter_upwards [affine_squares_small hs] with t ht
  intro x hx y hy
  have hh := ht x hx y hy
  have he : f (a+t*x,a+t*y) = sample a t x y := by ext <;> simp [f,sample] <;> ring
  exact he ▸ (show f (a+t*x,a+t*y) ∈ S from hh)

namespace PolarModel
variable {K L : Kernel} {a : ℝ} {e r s : ℕ} (M : PolarModel K L a e r s)
abbrev Variables (n : ℕ) := ℝ × (Fin (n+1) → ℝ)

def step {n : ℕ} (i : Fin (n+1)) : C(Variables n,ℝ) :=
  ⟨fun w => w.2 i - w.2 (finRotate _ i),by fun_prop⟩

def edge {n : ℕ} (a : ℝ) (i : Fin (n+1)) : C(Variables n,ℝ × ℝ) :=
  ⟨fun w => sample a w.1 (w.2 i) (w.2 (finRotate _ i)),by unfold sample; fun_prop⟩

def time (n : ℕ) : C(Variables n,ℝ) := ⟨Prod.fst,continuous_fst⟩

def leftAmp {n : ℕ} (i : Fin (n+1)) : C(Variables n,ℝ) :=
  M.base.comp (edge a i) + time n ^ e * (step i ^ e * M.magnitude.comp (edge a i))

def phaseCoeff (q : C(ℝ × ℝ,ℝ)) (m n : ℕ) (a : ℝ) : C(Variables n,ℝ) :=
  ∑ i, step i ^ m * q.comp (edge a i)

def magCoeff (n : ℕ) : C(Variables n,ℝ) :=
  productVariation (n+1) M.leftAmp (fun i => M.base.comp (edge a i))
    (fun i => step i ^ e * M.magnitude.comp (edge a i))

def halfAngle (n : ℕ) (ε : ℝ) : C(Variables n,ℝ) := ⟨fun w =>
  (w.1^r * phaseCoeff M.plus r n a w + ε * w.1^s * phaseCoeff M.minus s n a w)/2,by fun_prop⟩

def magIntegrand (n : ℕ) : C(Variables n,ℝ) :=
  M.magCoeff n * ⟨fun w => Real.cos (M.halfAngle n 1 w),by fun_prop⟩

def angleIntegrand (n : ℕ) : C(Variables n,ℝ) :=
  let X := phaseCoeff M.plus r n a
  let Y := phaseCoeff M.minus s n a
  ⟨fun w => (∏ i : Fin (n+1), M.base (edge a i w)) *
    (-(1/2:ℝ) * X w * Y w * Real.sinc (w.1^r*X w/2) * Real.sinc (w.1^s*Y w/2)),by
      apply Continuous.mul
      · exact continuous_finsetProd _ (fun _ _ => M.base.continuous.comp (edge _ _).continuous)
      · exact (((continuous_const.mul X.continuous).mul Y.continuous).mul
          (Real.continuous_sinc.comp (by fun_prop))).mul (Real.continuous_sinc.comp (by fun_prop))⟩

theorem phaseCoeff_apply (q : C(ℝ × ℝ,ℝ)) (m n : ℕ) (a : ℝ) (w : Variables n) :
    phaseCoeff q m n a w = ∑ i, (step i w)^m * q (edge a i w) := by
  simp [phaseCoeff,ContinuousMap.sum_apply]

theorem product_polar (T : Kernel) {n : ℕ} (a : ℝ) (w : Variables n) :
    (cycleProduct T a w.1 w.2).re =
      (∏ i : Fin (n+1), amplitude T (edge a i w)) *
        Real.cos (∑ i : Fin (n+1), angle T (edge a i w)) := by
  rw [← polar_product_real]
  unfold cycleProduct
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [polar_repr]
  exact congrArg T (endpoints_sample ..).symm

/-- Exact finite-cycle identity on the entire unit cube for all sufficiently
small signed lengths. Its two coefficients are jointly continuous even at t=0. -/
theorem difference (n : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ u ∈ unitCube (n+1),
    (cycleProduct K a t u).re - (cycleProduct L a t u).re =
      t^e * M.magIntegrand n (t,u) + t^(r+s) * M.angleIntegrand n (t,u) := by
  filter_upwards [samples_small M.agree] with t ht
  intro u hu
  let w : Variables n := (t,u)
  let A := fun i : Fin (n+1) => amplitude K (edge a i w)
  let B := fun i : Fin (n+1) => amplitude L (edge a i w)
  let V := fun i : Fin (n+1) => step i w ^ e * M.magnitude (edge a i w)
  have hedge (i : Fin (n+1)) := ht (u i) (hu i (mem_univ _)) (u (finRotate _ i))
    (hu (finRotate _ i) (mem_univ _))
  have hb (i) : B i = M.base (edge a i w) := (hedge i).1
  have hd (i) : A i - B i = t^e * V i := by
    have h := (hedge i).2.1
    simpa [ampDiff,A,B,V,edge,sample,w,step,mul_pow,mul_assoc] using h
  have hleft (i) : M.leftAmp i w = A i := by
    change M.base (edge a i w) + t^e*V i = A i
    rw [← hb,← hd]
    ring
  let ev := (Pi.evalRingHom (fun _ : Variables n => ℝ) w).comp ContinuousMap.coeFnRingHom
  have hmag : (∏ i,A i) - (∏ i,B i) = t^e * M.magCoeff n w := by
    rw [product_variation (n+1) A B V (t^e) hd]
    congr 1
    change _ = ev (productVariation (n+1) (fun i => M.leftAmp i) (fun i => M.base.comp (edge a i)) (fun i => step i ^ e * M.magnitude.comp (edge a i)))
    rw [map_productVariation]
    simp only [ev,RingHom.comp_apply,Pi.evalRingHom_apply,ContinuousMap.coeFnRingHom_apply]
    congr 1
    · exact funext fun i => (hleft i).symm
    · exact funext hb
  let X := phaseCoeff M.plus r n a w
  let Y := phaseCoeff M.minus s n a w
  let θ := ∑ i : Fin (n+1), angle K (edge a i w)
  let φ := ∑ i : Fin (n+1), angle L (edge a i w)
  have hs₁ : θ + φ = t^r * X := by
    unfold θ φ X
    rw [← Finset.sum_add_distrib,phaseCoeff_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa [angleSum,edge,sample,step,w,mul_pow,mul_assoc] using (hedge i).2.2.1
  have hs₂ : θ - φ = t^s * Y := by
    unfold θ φ Y
    rw [← Finset.sum_sub_distrib,phaseCoeff_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa [angleDiff,edge,sample,step,w,mul_pow,mul_assoc] using (hedge i).2.2.2
  have hk : θ = (t^r*X+t^s*Y)/2 := by linarith
  have hl : φ = (t^r*X-t^s*Y)/2 := by linarith
  have hcos := cosine_difference t X Y r s
  rw [← hk,← hl] at hcos
  have hθ : M.halfAngle n 1 w = θ := by simpa [halfAngle,X,Y,w] using hk.symm
  rw [product_polar K a w,product_polar L a w]
  change (∏ i,A i)*Real.cos θ - (∏ i,B i)*Real.cos φ =
    t^e*(M.magCoeff n w*Real.cos (M.halfAngle n 1 w)) +
    t^(r+s)*((∏ i : Fin (n+1), M.base (edge a i w)) *
      (-(1/2:ℝ)*X*Y*Real.sinc (t^r*X/2)*Real.sinc (t^s*Y/2)))
  rw [hθ,← Finset.prod_congr rfl (fun i _ => hb i)]
  linear_combination Real.cos θ*hmag + (∏ i,B i)*hcos

end PolarModel
end GapLaw

namespace GapLaw
open MeasureTheory Filter Set
open scoped Topology

def cycleWeight (κ : ℝ) (n : ℕ) : ℝ := -κ^(n+1)/(n+1:ℝ)

theorem integral_cycleTerm {K : Kernel} {a : ℝ} (hK : AnalyticAt ℝ K (a,a)) (κ : ℝ) (n : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), IntegrableOn (cycleProduct K a t (n := n)) (unitCube (n+1)) ∧
      (cycleTerm K a t κ n).re = cycleWeight κ n * t^(n+1) *
        ∫ u in unitCube (n+1), (cycleProduct K a t u).re := by
  filter_upwards [affine_squares_small hK.eventually_analyticAt] with t ht
  have hcon : ContinuousOn (cycleProduct K a t (n := n)) (unitCube (n+1)) := by
    intro u hu
    apply ContinuousAt.continuousWithinAt
    unfold cycleProduct
    have hi (i : Fin (n+1)) : ContinuousAt (fun v : Fin (n+1) → ℝ => K (a+t*v i,a+t*v (finRotate _ i))) u :=
      (ht (u i) (hu i (mem_univ _)) (u (finRotate _ i)) (hu _ (mem_univ _))).continuousAt.comp
            (f := fun v : Fin (n+1) → ℝ => (a+t*v i,a+t*v (finRotate _ i))) (by fun_prop)
    exact tendsto_finsetProd _ fun i _ => hi i
  have hi : IntegrableOn (cycleProduct K a t (n := n)) (unitCube (n+1)) := hcon.integrableOn_compact (compact_unitCube _)
  refine ⟨hi,?_⟩
  have he : -((κ:ℂ)*(t:ℂ))^(n+1)/((n:ℂ)+1) = ((cycleWeight κ n * t^(n+1) : ℝ) : ℂ) := by
    unfold cycleWeight
    push_cast
    rw [mul_pow]
    ring
  rw [cycleTerm_eq,he,Complex.re_ofReal_mul]
  congr 1
  exact (integral_re hi).symm

namespace PolarModel
variable {K L : Kernel} {a : ℝ} {e r s : ℕ} (M : PolarModel K L a e r s)

def magIntegral (n : ℕ) (t : ℝ) := ∫ u in unitCube (n+1), M.magIntegrand n (t,u)
def angleIntegral (n : ℕ) (t : ℝ) := ∫ u in unitCube (n+1), M.angleIntegrand n (t,u)

theorem magIntegral_continuous (n : ℕ) : Continuous (M.magIntegral n) :=
  continuous_parametric_integral_of_continuous (f := fun t u => M.magIntegrand n (t,u)) (M.magIntegrand n).continuous (compact_unitCube _)

theorem angleIntegral_continuous (n : ℕ) : Continuous (M.angleIntegral n) :=
  continuous_parametric_integral_of_continuous (f := fun t u => M.angleIntegrand n (t,u)) (M.angleIntegrand n).continuous (compact_unitCube _)

theorem term_difference (hK : AnalyticAt ℝ K (a,a)) (hL : AnalyticAt ℝ L (a,a))
    (κ : ℝ) (n : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ),
      (cycleTerm K a t κ n).re - (cycleTerm L a t κ n).re =
        cycleWeight κ n * (t^(e+(n+1))*M.magIntegral n t +
          t^((r+s)+(n+1))*M.angleIntegral n t) := by
  filter_upwards [M.difference n, integral_cycleTerm hK κ n, integral_cycleTerm hL κ n]
    with t he hK' hL'
  have hint (f : C(Variables n,ℝ)) : IntegrableOn (fun u => f (t,u)) (unitCube (n+1)) :=
    (f.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact (compact_unitCube _)
  have hi := setIntegral_congr_fun (μ := volume) ((compact_unitCube _).isClosed.measurableSet) he
  have hk : IntegrableOn (fun u => (cycleProduct K a t u).re) (unitCube (n+1)) := hK'.1.re
  have hl : IntegrableOn (fun u => (cycleProduct L a t u).re) (unitCube (n+1)) := hL'.1.re
  rw [integral_sub hk hl,integral_add ((hint _).const_mul _) ((hint _).const_mul _),
    integral_const_mul,integral_const_mul] at hi
  rw [hK'.2,hL'.2,← mul_sub,hi]
  simp only [pow_add,magIntegral,angleIntegral]
  ring

end PolarModel
end GapLaw

namespace GapLaw
open Set Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate

theorem zero_cycle_difference {U : Set ℝ} {K L : Kernel} {a : ℝ}
    (hU : IsOpen U) (ha : a ∈ U) (hd : ∀ x ∈ U, K (x,x) = L (x,x)) (κ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), (cycleTerm K a t κ 0).re - (cycleTerm L a t κ 0).re = 0 := by
  filter_upwards [affine_squares_small ((hU.prod hU).mem_nhds (show (a,a) ∈ U ×ˢ U from ⟨ha,ha⟩))] with t ht
  have he : cycleTerm K a t κ 0 = cycleTerm L a t κ 0 := by
    rw [cycleTerm_eq,cycleTerm_eq]
    congr 1
    apply setIntegral_congr_fun (compact_unitCube 1).isClosed.measurableSet
    intro u hu
    have hx := (ht (u 0) (hu 0 (mem_univ _)) (u 0) (hu 0 (mem_univ _))).1
    simpa [cycleProduct,Subsingleton.elim (finRotate 1 (0:Fin 1)) 0] using hd _ hx
  rw [he,sub_self]

private theorem rotate₂ : finRotate 2 (0:Fin 2) = 1 ∧ finRotate 2 (1:Fin 2) = 0 := by decide

theorem pair_product {U : Set ℝ} {K : Kernel} (hK : AnalyticHermitian U K) {a t : ℝ}
    (u : Fin 2 → ℝ) (hx : a+t*u 0 ∈ U) (hy : a+t*u 1 ∈ U) :
    (cycleProduct K a t u).re = (amplitude K (sample a t (u 0) (u 1)))^2 := by
  change (∏ i : Fin 2, K (a+t*u i,a+t*u (finRotate 2 i))).re = _
  simp only [Fin.prod_univ_two,rotate₂.1,rotate₂.2,amplitude,endpoints_sample,
    hK.hermitian _ hx _ hy,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem positive_on_cube {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    (hn : ∀ u, 0 ≤ f u) {w : Fin n → ℝ} (hw : ∀ i, w i ∈ Ioo 0 1) (hp : 0 < f w) :
    0 < ∫ u in unitCube n, f u := by
  let O := (univ.pi fun _ : Fin n => Ioo (0:ℝ) 1) ∩ {u | 0 < f u}
  have ho : IsOpen O := (isOpen_set_pi (Set.finite_univ) (fun _ _ => isOpen_Ioo)).inter (isOpen_lt continuous_const hf)
  have hwO : w ∈ O := ⟨fun i _ => hw i,hp⟩
  have hsub : O ⊆ Function.support f ∩ unitCube n := by
    intro u hu
    exact ⟨hu.2.ne', fun i hi => ⟨(hu.1 i hi).1.le,(hu.1 i hi).2.le⟩⟩
  rw [integral_pos_iff_support_of_nonneg hn (hf.continuousOn.integrableOn_compact (compact_unitCube n)),
    Measure.restrict_apply hf.isOpen_support.measurableSet]
  exact (ho.measure_pos volume ⟨w,hwO⟩).trans_le (measure_mono hsub)

def squareMoment (e : ℕ) := ∫ u : Fin 2 → ℝ in unitCube 2, (u 0-u 1)^e

theorem squareMoment_pos {e : ℕ} (he : Even e) : 0 < squareMoment e := by
  apply positive_on_cube (w := ![1/4,3/4]) (by fun_prop) (fun _ => he.pow_nonneg _)
  · intro i
    fin_cases i <;> norm_num
  · exact he.pow_pos (by norm_num)

def triangleMoment (r s : ℕ) := ∫ u : Fin 3 → ℝ in unitCube 3,
  GapLaw.IntegralKernel.Triangle.phase r (u 0) (u 1) (u 2) * GapLaw.IntegralKernel.Triangle.phase s (u 0) (u 1) (u 2)

theorem triangleMoment_pos {r s : ℕ} (hr : Odd r) (hs : Odd s) (hr₃ : 3 ≤ r) (hs₃ : 3 ≤ s) :
    0 < triangleMoment r s := by
  apply positive_on_cube (w := ![1/4,1/2,3/4]) (by unfold GapLaw.IntegralKernel.Triangle.phase; fun_prop)
    (fun _ => GapLaw.IntegralKernel.Triangle.mixed_nonneg r s hr hs hr₃ hs₃ _ _ _)
  · intro i
    fin_cases i <;> norm_num
  · change 0 < GapLaw.IntegralKernel.Triangle.phase r (1/4) (1/2) (3/4) * GapLaw.IntegralKernel.Triangle.phase s (1/4) (1/2) (3/4)
    exact mul_pos (GapLaw.IntegralKernel.Triangle.phase_pos_ordered r hr hr₃ (by norm_num) (by norm_num))
      (GapLaw.IntegralKernel.Triangle.phase_pos_ordered s hs hs₃ (by norm_num) (by norm_num))

namespace PolarModel
variable {K L : Kernel} {a : ℝ} {e r s : ℕ} (M : PolarModel K L a e r s)

def pairIntegrand : C(Variables 1,ℝ) := step (0 : Fin 2)^e *
  M.magnitude.comp (edge a 0) * (M.leftAmp 0 + M.base.comp (edge a 0))

def pairIntegral (t : ℝ) := ∫ u in unitCube 2, M.pairIntegrand (t,u)

theorem pairIntegral_continuous : Continuous M.pairIntegral :=
  continuous_parametric_integral_of_continuous (f := fun t u => M.pairIntegrand (t,u))
    M.pairIntegrand.continuous (compact_unitCube _)

theorem base_pos {U : Set ℝ} (hL : AnalyticHermitian U L) (ha : a ∈ U) : 0 < M.base (a,0) := by
  rw [← M.agree.self_of_nhds.1,(polar_diagonal hL ha).1]
  exact hL.diagonal_pos a ha

theorem pairIntegral_zero (he : 0 < e) :
    M.pairIntegral 0 = (2*M.base (a,0)*M.magnitude (a,0)) * squareMoment e := by
  rw [pairIntegral,squareMoment,← integral_const_mul]
  apply setIntegral_congr_fun (compact_unitCube 2).isClosed.measurableSet
  intro u _
  simp [pairIntegrand,leftAmp,step,edge,time,sample,rotate₂.1,he.ne']
  ring

theorem phaseCoeff_zero (q : C(ℝ × ℝ,ℝ)) (m : ℕ) (u : Fin 3 → ℝ) :
    phaseCoeff q m 2 a (0,u) = q (a,0) * GapLaw.IntegralKernel.Triangle.phase m (u 0) (u 1) (u 2) := by
  rw [phaseCoeff_apply]
  simp [Fin.sum_univ_three,step,edge,sample,GapLaw.IntegralKernel.Triangle.phase]
  ring

theorem angleIntegral_triangle (hr : 0 < r) (hs : 0 < s) :
    M.angleIntegral 2 0 = (-(1/2:ℝ)*M.base (a,0)^3*M.plus (a,0)*M.minus (a,0)) * triangleMoment r s := by
  rw [angleIntegral,triangleMoment,← integral_const_mul]
  apply setIntegral_congr_fun (compact_unitCube 3).isClosed.measurableSet
  intro u _
  simp [angleIntegrand,edge,sample,phaseCoeff_zero,hr.ne',hs.ne',Real.sinc_zero]
  ring

theorem pair_term {U : Set ℝ} (hU : IsOpen U) (hK : AnalyticHermitian U K) (hL : AnalyticHermitian U L)
    (ha : a ∈ U) (κ : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ),
    (cycleTerm K a t κ 1).re - (cycleTerm L a t κ 1).re = cycleWeight κ 1 * t^(e+2) * M.pairIntegral t := by
  filter_upwards [integral_cycleTerm (hK.analytic _ ⟨ha,ha⟩) κ 1,integral_cycleTerm (hL.analytic _ ⟨ha,ha⟩) κ 1,
    samples_small M.agree,affine_squares_small ((hU.prod hU).mem_nhds (show (a,a) ∈ U ×ˢ U from ⟨ha,ha⟩))]
    with t hK' hL' hM ht
  have hd (u : Fin 2 → ℝ) (hu : u ∈ unitCube 2) :
      (cycleProduct K a t u).re - (cycleProduct L a t u).re = t^e * M.pairIntegrand (t,u) := by
    let z := sample a t (u 0) (u 1)
    have hm := hM _ (hu 0 (mem_univ _)) _ (hu 1 (mem_univ _))
    have hdom := ht _ (hu 0 (mem_univ _)) _ (hu 1 (mem_univ _))
    rw [pair_product hK _ hdom.1 hdom.2,pair_product hL _ hdom.1 hdom.2]
    have h := hm.2.1
    change amplitude K z - amplitude L z = (t*(u 0-u 1))^e * M.magnitude z at h
    have hb : amplitude L z = M.base z := hm.1
    rw [mul_pow,hb] at h
    have hk : amplitude K z = M.base z + t^e*((u 0-u 1)^e*M.magnitude z) := by linarith only [h]
    simp only [pairIntegrand,leftAmp,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.pow_apply,
      ContinuousMap.comp_apply,step,edge,time,ContinuousMap.coe_mk,rotate₂.1]
    change amplitude K z ^ 2 - amplitude L z ^ 2 = _
    rw [hk,hb]
    ring
  have hi := setIntegral_congr_fun (μ := volume) (compact_unitCube 2).isClosed.measurableSet hd
  have hk : IntegrableOn (fun u => (cycleProduct K a t u).re) (unitCube 2) := hK'.1.re
  have hl : IntegrableOn (fun u => (cycleProduct L a t u).re) (unitCube 2) := hL'.1.re
  rw [integral_sub hk hl,integral_const_mul] at hi
  rw [hK'.2,hL'.2,← mul_sub,hi,pairIntegral,pow_add]
  ring

end PolarModel
end GapLaw
