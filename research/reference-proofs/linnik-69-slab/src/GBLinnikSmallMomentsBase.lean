import GBLinnikSmallScalar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace GBLinnikSmallMomentsBase

lemma exp_tail_moment0 {d : ℝ} (hd : 0<d) (b : ℝ) :
    (∫ t in Ioi b, Real.exp (-(d*t))) = Real.exp (-(d*b))/d := by
  simpa only [neg_mul,neg_neg,neg_div_neg_eq] using integral_exp_mul_Ioi (a:=-d) (neg_neg_of_pos hd) b

lemma exp_tail_moment1 {d : ℝ} (hd : 0<d) (b : ℝ) :
    (∫ t in Ioi b, t*Real.exp (-(d*t))) = (b/d+1/d^2)*Real.exp (-(d*b)) := by
  let g (x : ℝ) := -(x/d+1/d^2)*Real.exp (-(d*x))
  have hD (x : ℝ) : HasDerivAt g (x*Real.exp (-(d*x))) x := by
    have h₁ := (((hasDerivAt_id x).div_const d).add_const (1/d^2)).neg
    have h₂ := (((hasDerivAt_id x).const_mul d).neg).exp
    convert h₁.mul h₂ using 1
    · rfl
    · simp only [Pi.neg_apply, id_eq, mul_one,neg_mul]
      field_simp [hd.ne']
      ring
  have hF : Tendsto g atTop (𝓝 0) := by
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) d hd
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) d hd
    simp only [Real.rpow_one,Real.rpow_zero,one_mul] at h1 h0
    have h := ((h1.div_const d).add (h0.const_mul (1/d^2))).neg
    simp only [zero_div,mul_zero,add_zero,neg_zero] at h
    convert h using 1
    funext x
    unfold g
    ring
  have hI : IntegrableOn (fun t : ℝ => t*Real.exp (-(d*t))) (Ioi b) := by
    have h0 : IntegrableOn (fun t : ℝ => t*Real.exp (-(d*t))) (Ioi 0) := by
      simpa only [Real.rpow_one,neg_mul] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(1:ℝ)) (p:=(1:ℝ)) (b:=d)
          (by norm_num) (by norm_num) hd
    by_cases hb : 0≤b
    · exact h0.mono_set (fun x hx => hb.trans_lt hx)
    · have hC : Continuous (fun t : ℝ => t*Real.exp (-(d*t))) := by fun_prop
      have h := (hC.integrableOn_Icc (a:=b) (b:=0) (μ:=volume)).mono_set Ioc_subset_Icc_self
      have hu : Ioc b 0 ∪ Ioi 0 = Ioi b := Ioc_union_Ioi_eq_Ioi (by linarith)
      rw [←hu,integrableOn_union]
      exact ⟨h,h0⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hD x) hI hF]
  unfold g
  ring

lemma rpow_half_interval {b : ℝ} (hb : 0<b) :
    (∫ t in Ioc 0 b, t^(-(1/2):ℝ)) = 2*√b := by
  rw [←intervalIntegral.integral_of_le hb.le, integral_rpow (Or.inl (by norm_num))]
  norm_num
  rw [←Real.sqrt_eq_rpow]
  ring

lemma rpow_half_moment {b : ℝ} (hb : 0<b) :
    (∫ t in Ioc 0 b, t*t^(-(1/2):ℝ)) = (2/3)*b*√b := by
  have hp : (∫ t in Ioc 0 b, t*t^(-(1/2):ℝ)) =
      ∫ t in Ioc 0 b, t^(1/2:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hh : 0<t := ht.1
    change t*t^(-(1/2):ℝ) = t^(1/2:ℝ)
    nth_rewrite 1 [← Real.rpow_one t]
    rw [← Real.rpow_add hh]
    norm_num
  rw [hp, ←intervalIntegral.integral_of_le hb.le, integral_rpow (Or.inl (by norm_num))]
  have h1 : (1/2:ℝ)+1 = 1+1/2 := by ring
  rw [h1, Real.rpow_add hb, Real.rpow_one,←Real.sqrt_eq_rpow]
  norm_num
  ring

#print axioms exp_tail_moment1
#print axioms rpow_half_interval
#print axioms rpow_half_moment
end GBLinnikSmallMomentsBase
