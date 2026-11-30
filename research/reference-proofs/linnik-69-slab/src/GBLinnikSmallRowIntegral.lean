import GBLinnikSmallPadNumeric
import GBLinnikWeilSmallTransferActual

open MeasureTheory Real Set
noncomputable section
namespace GBLinnikSmallRowIntegral
open GBLinnikWeilSmallShift GBLinnikSmallHShape GBLinnikSmallJoint
open GBLinnikSmallPadNumeric GBLinnikSmallScalar

lemma even_integral (f : ℝ → ℝ) (he : Function.Even f)
    (hi : IntegrableOn f (Ioi 0)) :
    Integrable f ∧ (∫ t, f t)=2*(∫ t in Ioi 0,f t) := by
  have hm : MeasurableEmbedding (fun t : ℝ => -t) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hbody := ((Measure.measurePreserving_neg (μ := (volume : Measure ℝ))).integrableOn_comp_preimage hm).2 hi
  have hS : (fun t : ℝ => -t) ⁻¹' Ioi 0 = Iio 0 := by
    ext t; simp only [mem_preimage,mem_Ioi,mem_Iio,neg_pos]
  rw [hS] at hbody
  have hL' : IntegrableOn f (Iio 0) := IntegrableOn.congr_fun hbody (fun t _ => he t) measurableSet_Iio
  have hL : IntegrableOn f (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]; exact hL'
  have hI : IntegrableOn f univ := by
    rw [←Iic_union_Ioi,integrableOn_union]
    exact ⟨hL,hi⟩
  refine ⟨integrableOn_univ.mp hI,?_⟩
  have heq : (∫ t in Iic 0,f t) = ∫ t in Ioi 0,f t := by
    calc
      _ = ∫ t in Iic (0:ℝ), f (-t) :=
        setIntegral_congr_fun measurableSet_Iic (fun t _ => (he t).symm)
      _ = _ := by simpa only [neg_zero] using integral_comp_neg_Iic 0 f
  have hsum := setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hL hi
  rw [Iic_union_Ioi,setIntegral_univ,heq] at hsum
  rw [hsum]
  ring

theorem affine_integral {U S : ℝ} (hU : 290≤U) (hS : 0≤S) (a b : ℝ) :
    Integrable (fun t => pad (H (delta U)) S t*(a+b*|t|)) ∧
    (∫ t, pad (H (delta U)) S t*(a+b*|t|)) =
      2*(a*M0 U S+b*M1 U S) := by
  have h := padded_integrals hU hS
  let f (t : ℝ) := pad (H (delta U)) S t*(a+b*|t|)
  have he : Function.Even f := by intro t; simp [f,pad,abs_neg]
  have heq (t : ℝ) (ht : t∈Ioi (0:ℝ)) :
      f t = a*pad (H (delta U)) S t+b*(t*pad (H (delta U)) S t) := by
    unfold f
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    ring
  have hI : IntegrableOn f (Ioi 0) := by
    have hJ : IntegrableOn (fun t => a*pad (H (delta U)) S t+b*(t*pad (H (delta U)) S t)) (Ioi 0) :=
      (h.1.const_mul a).add (h.2.1.const_mul b)
    exact IntegrableOn.congr_fun hJ (fun t ht => (heq t ht).symm) measurableSet_Ioi
  obtain ⟨hIT,hT⟩ := even_integral f he hI
  refine ⟨hIT,?_⟩
  rw [hT,setIntegral_congr_fun measurableSet_Ioi heq,
    integral_add (h.1.const_mul a) (h.2.1.const_mul b),integral_const_mul,integral_const_mul]
  rfl

lemma log_million : Real.log (1000000+4) ≤14 := by
  have he : 2.718≤Real.exp 1 := GBLinnikE2Scalar.e1_bounds.1
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718) he 14
  have hEq : Real.exp 14=(Real.exp 1)^14 := by
    rw [←Real.exp_nat_mul]; norm_num
  apply (Real.log_le_iff_le_exp (by norm_num : 0<(1000000+4:ℝ))).2
  rw [hEq]
  exact (show (1000000+4:ℝ)≤2.718^14 by norm_num).trans hp

lemma principal_const_mid {U L : ℝ} (hU : 290≤U) (hU' : U≤1000000) (hL : 50≤L) :
    (Real.log (U+4)+47/15)/L ≤ 0.35 := by
  have h := (Real.log_le_log (by linarith : 0<U+4) (by linarith : U+4≤1000000+4)).trans log_million
  apply (div_le_iff₀ (by linarith : 0<L)).2
  linarith

lemma principal_const_far {U Y : ℝ} (hU : 290≤U) (hY : 1<Y)
    (hL : 50≤Real.log Y) (hUY : U≤(2*Real.pi/cD)*√Y) :
    (Real.log (U+4)+47/15)/Real.log Y ≤ 0.61 := by
  have hs := (Real.le_sqrt (by norm_num) (by linarith : 0≤Y)).2 (by linarith : (1:ℝ)^2≤Y)
  have hC : 2*Real.pi/cD+4 ≤ Real.exp 2 := by
    have hp := Real.pi_lt_d6
    have he := GBLinnikE2Scalar.e1_bounds.1
    unfold GBLinnikE2Scalar.e1 at he
    have hp' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718) he 2
    rw [show (2:ℝ)=(2:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    unfold cD
    norm_num at *
    linarith
  have hh : U+4 ≤ Real.exp 2*√Y := by
    have hX := mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg Y)
    nlinarith only [hX,hs,hUY]
  have h := Real.log_le_log (by linarith : 0<U+4) hh
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.2 (by linarith)).ne',
    Real.log_exp,Real.log_sqrt (by linarith)] at h
  apply (div_le_iff₀ (by linarith : 0<Real.log Y)).2
  linarith

#print axioms affine_integral
#print axioms principal_const_mid
#print axioms principal_const_far
end GBLinnikSmallRowIntegral
