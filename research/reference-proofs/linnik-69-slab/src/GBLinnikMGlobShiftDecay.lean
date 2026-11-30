import GBLinnikMGlobShiftFixed

open MeasureTheory Real
namespace GBLinnikMGlobPointwise
open GBLinnikMajorAnalyticLaplace
open GBLinnikMajorAnalyticFourierTransfer (osc)
local notation "E" => Complex.exp

/-- Same elementary compact Laplace computation as the existing right
half-plane theorem, requiring only the three nonzero factors. -/
private theorem compact_laplace_off_three (u : ℂ)
    (h0 : u≠0) (hp : u+step≠0) (hm : u-step≠0) :
    (∫ x in (0:ℝ)..1, E (u*(x:ℂ)) * ((Real.sin (Real.pi*x)^2 : ℝ) : ℂ)) =
      (2 * (Real.pi : ℂ)^2 * numerator u) / (u*(u^2+4*(Real.pi : ℂ)^2)) := by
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

/-- Off the compact major-arc width, exact cubic Fourier decay of sin². -/
theorem taperOsc_decay {d : ℝ} (hd : 16 ≤ |d|) :
    ‖taperOsc d‖ ≤ 1/(2*π* |d| *(|d|^2-1)) := by
  let u := GBLinnikLaplaceTail.u 0 (-d)
  have hu : u=step*(d:ℂ) := by
    unfold u GBLinnikLaplaceTail.u step
    push_cast
    ring
  have hc : GBLinnikLaplaceTail.c = step := by
    unfold GBLinnikLaplaceTail.c step
    push_cast
    rfl
  have hD := GBLinnikLaplaceTail.denom 0 (-d) (by simpa only [abs_neg] using hd)
  rw [abs_neg,hc] at hD
  change (2*π)^3* |d| *(|d|^2-1) ≤ ‖u*(u+step)*(u-step)‖ at hD
  have hD₀ : 0<(2*π)^3* |d| *(|d|^2-1) := by
    have hsq := mul_le_mul hd hd (by norm_num : (0:ℝ)≤16) (abs_nonneg d)
    have hx : 0 < |d| := by linarith
    apply mul_pos (mul_pos (by positivity) hx)
    nlinarith only [hsq]
  have hne : u*(u+step)*(u-step) ≠ 0 := norm_pos_iff.mp (hD₀.trans_le hD)
  have h₀ : u≠0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).1
  have h₁ : u+step≠0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).2
  have h₂ : u-step≠0 := (mul_ne_zero_iff.mp hne).2
  have hT : taperOsc d = (2 * (π : ℂ)^2 * numerator u) / (u*(u^2+4*(π:ℂ)^2)) := by
    rw [←compact_laplace_off_three u h₀ h₁ h₂]
    unfold taperOsc
    apply intervalIntegral.integral_congr
    intro x _
    rw [hu]
    unfold osc
    push_cast
    rw [show (step*(d:ℂ))*(x:ℂ)=step*((d:ℂ)*(x:ℂ)) by ring]
    exact mul_comm _ _
  have hfac : u^2+4*(π:ℂ)^2=(u+step)*(u-step) := by
    unfold step
    linear_combination 4*(π:ℂ)^2*Complex.I_sq
  have hre : u.re=0 := by unfold u GBLinnikLaplaceTail.u; simp [Complex.mul_re]
  have hnum : ‖numerator u‖ ≤ 2 := by
    unfold numerator
    exact (norm_sub_le _ _).trans_eq (by norm_num [Complex.norm_exp,hre])
  have hB : ‖(2:ℂ)*(π:ℂ)^2*numerator u‖ ≤ 4*π^2 := by
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
    exact (mul_le_mul_of_nonneg_left hnum (by positivity : 0≤2*π^2)).trans_eq (by ring)
  rw [hT,hfac,←mul_assoc,norm_div]
  refine (div_le_div₀ (by positivity) hB hD₀ hD).trans_eq ?_
  have hP := Real.pi_ne_zero
  have hd0 : |d|≠0 := by linarith
  have hd1 : |d|^2-1≠0 := by
    have hs := mul_le_mul hd hd (by norm_num : (0:ℝ)≤16) (abs_nonneg d)
    nlinarith only [hs]
  field_simp [hP,hd0,hd1]
  <;> ring

#print axioms taperOsc_decay
end GBLinnikMGlobPointwise
