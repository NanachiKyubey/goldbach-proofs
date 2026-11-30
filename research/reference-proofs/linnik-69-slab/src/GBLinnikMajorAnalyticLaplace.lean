import GBLinnikFourier
import Mathlib.Analysis.Fourier.Inversion

open MeasureTheory
namespace GBLinnikMajorAnalyticLaplace

noncomputable def step : ℂ := 2 * (Real.pi : ℂ) * Complex.I
noncomputable def numerator (u : ℂ) : ℂ := Complex.exp u - 1

theorem step_re : step.re = 0 := by simp [step, Complex.mul_re]
theorem exp_step : Complex.exp step = 1 := Complex.exp_two_pi_mul_I
theorem exp_add_step (u : ℂ) : Complex.exp (u+step) = Complex.exp u := by
  rw [Complex.exp_add,exp_step,mul_one]
theorem exp_sub_step (u : ℂ) : Complex.exp (u-step) = Complex.exp u := by
  rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_neg,exp_step,inv_one,mul_one]

local notation "E" => Complex.exp

theorem sine_expansion (x : ℝ) :
    ((Real.sin (Real.pi*x)^2 : ℝ) : ℂ) =
      1/2 - E (step*(x:ℂ))/4 - E (-(step*(x:ℂ)))/4 := by
  rw [Real.sin_sq_eq_half_sub]
  push_cast
  rw [Complex.cos]
  have h : (2* ((Real.pi : ℂ) * (x:ℂ))) * Complex.I = step*(x:ℂ) := by
    unfold step; ring
  have hm : (-(2 * ((Real.pi : ℂ) * (x:ℂ)))) * Complex.I = -(step*(x:ℂ)) := by
    unfold step; ring
  rw [h,hm]
  ring

theorem compact_laplace (u : ℂ) (hu : 0 < u.re) :
    (∫ x in (0:ℝ)..1, E (u*(x:ℂ)) * ((Real.sin (Real.pi*x)^2 : ℝ) : ℂ)) =
      (2 * (Real.pi : ℂ)^2 * numerator u) / (u*(u^2+4*(Real.pi : ℂ)^2)) := by
  have hz (v : ℂ) (h : 0 < v.re) : v ≠ 0 := by
    intro he
    rw [he,Complex.zero_re] at h
    exact lt_irrefl _ h
  have h0 := hz u hu
  have hp := hz (u+step) (by simpa [Complex.add_re,step_re] using hu)
  have hm := hz (u-step) (by simpa [Complex.sub_re,step_re] using hu)
  have he (x : ℝ) : E (u*(x:ℂ)) * ((Real.sin (Real.pi*x)^2 : ℝ) : ℂ) =
      E (u*(x:ℂ))/2 - E ((u+step)*(x:ℂ))/4 - E ((u-step)*(x:ℂ))/4 := by
    rw [sine_expansion]
    have ha : (u+step)*(x:ℂ) = u*(x:ℂ)+step*(x:ℂ) := by ring
    have hb : (u-step)*(x:ℂ) = u*(x:ℂ)+ -(step*(x:ℂ)) := by ring
    rw [ha,hb,Complex.exp_add,Complex.exp_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub]
  simp only [intervalIntegral.integral_div]
  rw [integral_exp_mul_complex h0,integral_exp_mul_complex hp,integral_exp_mul_complex hm]
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,
    exp_add_step, exp_sub_step, numerator]
  have hs : u^2+4*(Real.pi : ℂ)^2 = (u+step)*(u-step) := by
    unfold step
    linear_combination 4*(Real.pi : ℂ)^2*Complex.I_sq
  rw [hs]
  field_simp
  unfold step
  linear_combination -16 * (Real.pi : ℂ)^2 * (E u - 1) * Complex.I_sq
  all_goals apply Continuous.intervalIntegrable; fun_prop

end GBLinnikMajorAnalyticLaplace

#print axioms GBLinnikMajorAnalyticLaplace.compact_laplace
