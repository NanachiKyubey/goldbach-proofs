import GBLinnikMajorAnalyticFourierTaper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Real
open scoped FourierTransform
namespace GBLinnikMajorAnalyticFourierL1
open GBLinnikMajorAnalyticLaplace GBLinnikMajorAnalyticFourierTaper

private theorem step_add (a v : ℝ) : param a v + step = param a (v-1) := by
  unfold param
  push_cast
  ring

private theorem step_sub (a v : ℝ) : param a v - step = param a (v+1) := by
  unfold param
  push_cast
  ring

private theorem norm_a (a v : ℝ) : a ≤ ‖param a v‖ := by
  simpa only [param_re] using (le_abs_self (param a v).re).trans (Complex.abs_re_le_norm _)

private theorem norm_v (a v : ℝ) : 2*π*|v| ≤ ‖param a v‖ := by
  have h : (param a v).im = - (2*π*v) := by
    simp [param,step,Complex.mul_im,Complex.mul_re]
  have hp : 0 ≤ 2*π := by positivity
  simpa only [h, abs_neg,abs_mul,abs_of_nonneg hp] using Complex.abs_im_le_norm (param a v)

theorem l1 (a : ℝ) (ha : 0 < a) : Integrable (𝓕 (taper a)) := by
  let C := 5/a^3+2/a
  let D := 2*π^2*(Real.exp a+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd (v : ℝ) : 1 + v^2 ≤ C*(‖param a v‖*‖param a (v-1)‖*‖param a (v+1)‖) := by
    have h0 := norm_a a v
    have hp := norm_a a (v-1)
    have hm := norm_a a (v+1)
    let X := ‖param a v‖*‖param a (v-1)‖*‖param a (v+1)‖
    have hX : 0 ≤ X := by dsimp [X]; positivity
    by_cases hv : |v| ≤ 2
    · have hX' : a^3 ≤ X := by
        unfold X
        have h' := mul_le_mul h0 hp ha.le (norm_nonneg _)
        simpa only [pow_succ,pow_one,pow_zero,one_mul] using mul_le_mul h' hm (by positivity) (by positivity)
      have hV : v^2 ≤ 4 := by
        have H : |v|^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
        rw [sq_abs] at H
        norm_num at H
        exact H
      have hC' : 5/a^3 ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
      calc
        1 + v^2 ≤ 5 := by linarith
        _ = (5/a^3)*a^3 := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ C*X := mul_le_mul hC' hX' (by positivity) hC
    · have hv' : 2 ≤ |v| := (lt_of_not_ge hv).le
      have hp' : |v| ≤ ‖param a (v-1)‖ := by
        have ht : |v| ≤ |v-1|+1 := by
          have h := abs_add_le (v-1) (1:ℝ)
          simpa using h
        have ht' : |v| ≤ 2*|v-1| := by linarith
        exact ht'.trans ((by nlinarith [one_le_pi_div_two, abs_nonneg (v-1)] :
          2*|v-1| ≤ 2*π*|v-1|).trans (norm_v a (v-1)))
      have hm' : |v| ≤ ‖param a (v+1)‖ := by
        have ht : |v| ≤ |v+1|+1 := by
          have h := abs_add_le (v+1) (-1:ℝ)
          simpa using h
        have ht' : |v| ≤ 2*|v+1| := by linarith
        exact ht'.trans ((by nlinarith [one_le_pi_div_two, abs_nonneg (v+1)] :
          2*|v+1| ≤ 2*π*|v+1|).trans (norm_v a (v+1)))
      have hX' : a*v^2 ≤ X := by
        unfold X
        calc
          a*v^2 = a*|v| * |v| := by rw [← sq_abs v]; ring
          _ ≤ _ := mul_le_mul (mul_le_mul h0 hp' (abs_nonneg _) (norm_nonneg _)) hm'
            (abs_nonneg _) (by positivity)
      have hV : 1 ≤ v^2 := by
        have hh : (2:ℝ)^2 ≤ |v|^2 := pow_le_pow_left₀ (by norm_num) hv' 2
        rw [sq_abs] at hh
        linarith
      have hC' : 2/a ≤ C := by dsimp [C]; exact le_add_of_nonneg_left (by positivity)
      calc
        1+v^2 ≤ 2*v^2 := by linarith
        _ = (2/a)*(a*v^2) := by field_simp
        _ ≤ C*X := mul_le_mul hC' hX' (by positivity) hC
  have hw : Integrable (fun v : ℝ => (D*C)* (1+v^2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  apply hw.mono' ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (taper_integrable a)).aestronglyMeasurable)
  filter_upwards with v
  change ‖𝓕 (taper a) v‖ ≤ D*C*(1+v^2)⁻¹
  rw [fourierTaper_eq a v ha]
  have hs (u : ℂ) : u^2+4*(π:ℂ)^2 = (u+step)*(u-step) := by
    unfold step
    linear_combination 4*(π:ℂ)^2*Complex.I_sq
  rw [hs,norm_div,step_add,step_sub]
  have hn : ‖2*(π:ℂ)^2*numerator (param a v)‖ ≤ D := by
    unfold numerator D
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg pi_pos.le]
    have hp := norm_sub_le (Complex.exp (param a v)) 1
    rw [Complex.norm_exp,param_re,norm_one] at hp
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hden : 0 < ‖param a v‖ * (‖param a (v-1)‖ * ‖param a (v+1)‖) := by
    exact mul_pos (ha.trans_le (norm_a a v))
      (mul_pos (ha.trans_le (norm_a a _)) (ha.trans_le (norm_a a _)))
  rw [norm_mul (param a v),norm_mul (param a (v-1)), ← div_eq_mul_inv]
  apply (div_le_div_of_nonneg_right hn hden.le).trans
  rw [div_le_div_iff₀ hden (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (hd v) hD
  rw [mul_assoc] at hh
  nlinarith only [hh]

end GBLinnikMajorAnalyticFourierL1

#print axioms GBLinnikMajorAnalyticFourierL1.l1
