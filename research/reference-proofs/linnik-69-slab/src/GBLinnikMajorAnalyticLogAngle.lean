import GBLinnikMajorAnalyticCriticalGamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

namespace GBLinnikMajorAnalyticLogAngle

noncomputable def theta (v : ℝ) := Real.arctan (Real.sqrt (Real.exp (2*v)-1))

theorem theta_eq_arctan {U : ℝ} (hU : 0 ≤ U) :
    theta (Real.log (Real.sqrt (1+U^2))) = Real.arctan U := by
  unfold theta
  have hs : 0 < Real.sqrt (1+U^2) := Real.sqrt_pos.2 (by positivity)
  rw [two_mul,Real.exp_add,Real.exp_log hs,← sq,Real.sq_sqrt (by positivity)]
  ring_nf
  rw [Real.sqrt_sq hU]

theorem theta_deriv_simple {v : ℝ} (hv : 0 < v) :
    HasDerivAt theta (1 / Real.sqrt (Real.exp (2*v)-1)) v := by
  unfold theta
  have he : 0 < Real.exp (2*v)-1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity))
  have h0 : HasDerivAt (fun x : ℝ => Real.exp (2*x)-1) (Real.exp (2*v)*2) v := by
    simpa using ((Real.hasDerivAt_exp (2*v)).comp v ((hasDerivAt_id v).const_mul 2)).sub_const 1
  have h1 := (Real.hasDerivAt_sqrt he.ne').comp v h0
  have h2 := (Real.hasDerivAt_arctan _).comp v h1
  convert h2 using 1
  · rfl
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt he.le]
  have hs : Real.sqrt (Real.exp (2*v)-1) ≠ 0 := (Real.sqrt_pos.2 he).ne'
  have hp := (Real.exp_pos (2*v)).ne'
  ring_nf
  field_simp

theorem theta_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt theta (Real.exp (-v) / Real.sqrt (1-(Real.exp (-v))^2)) v := by
  convert theta_deriv_simple hv using 1
  have hev : 0 < Real.exp (2*v)-1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity))
  have hneg : 0 ≤ 1-(Real.exp (-v))^2 := by
    have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hv)
    nlinarith [Real.exp_pos (-v)]
  have heq : Real.exp (2*v)-1 = (Real.exp v)^2 * (1-(Real.exp (-v))^2) := by
    rw [two_mul,Real.exp_add,Real.exp_neg]
    field_simp
  rw [heq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Real.exp_pos _).le,Real.exp_neg]
  simp [div_eq_mul_inv,mul_comm]

theorem theta_deriv_le {v : ℝ} (hv : 1 ≤ v) :
    deriv theta v ≤ (269/250 : ℝ) * Real.exp (-v) := by
  rw [(theta_deriv (by linarith : 0 < v)).deriv]
  have hE : (Real.exp (-v))^2 ≤ (Real.exp (-1:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (Real.exp_le_exp.mpr (by linarith)) 2
  have hbound : (250/269:ℝ)^2 ≤ 1-(Real.exp (-v))^2 := by
    have hN : (Real.exp (-1:ℝ))^2 ≤ (100/271 : ℝ)^2 := by
      apply pow_le_pow_left₀ (by positivity) _ 2
      rw [Real.exp_neg]
      have hr := Real.exp_one_gt_d9
      exact (by rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith)
    nlinarith only [hE,hN]
  have hS := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_sq (by norm_num : 0 ≤ (250/269:ℝ))] at hS
  have hs : 0 < Real.sqrt (1-(Real.exp (-v))^2) := lt_of_lt_of_le (by norm_num) hS
  rw [div_le_iff₀ hs]
  have h := mul_le_mul_of_nonneg_left hS (show 0 ≤ (269/250:ℝ)*Real.exp (-v) by positivity)
  nlinarith only [h]

end GBLinnikMajorAnalyticLogAngle
#print axioms GBLinnikMajorAnalyticLogAngle.theta_deriv_le
