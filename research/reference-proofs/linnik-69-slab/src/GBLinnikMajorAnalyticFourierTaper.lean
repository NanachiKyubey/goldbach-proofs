import GBLinnikMajorAnalyticLaplace

open MeasureTheory Set Real
open scoped FourierTransform
namespace GBLinnikMajorAnalyticFourierTaper
open GBLinnikMajorAnalyticLaplace

noncomputable def damp (a : ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((a*x : ℝ) : ℂ) * ((Real.sin (π*x)^2 : ℝ) : ℂ)

noncomputable def taper (a : ℝ) : ℝ → ℂ := (Icc 0 1).indicator (damp a)

noncomputable def param (a v : ℝ) : ℂ := (a : ℂ) - step * (v : ℂ)

theorem param_re (a v : ℝ) : (param a v).re = a := by
  simp [param,step,Complex.mul_re]

theorem taper_integrable (a : ℝ) : Integrable (taper a) := by
  unfold taper
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  apply Continuous.integrableOn_Icc
  unfold damp
  fun_prop

theorem taper_continuous (a : ℝ) : Continuous (taper a) := by
  unfold taper
  apply continuous_indicator
  · intro x hx
    rw [frontier_Icc (show (0:ℝ) ≤ 1 by norm_num)] at hx
    simp at hx
    rcases hx with rfl | rfl <;> simp [damp]
  · unfold damp
    fun_prop

theorem fourierTaper_eq (a v : ℝ) (ha : 0 < a) :
    𝓕 (taper a) v = 2*(π:ℂ)^2*numerator (param a v) /
      (param a v*((param a v)^2+4*(π:ℂ)^2)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul, taper]
  have h (x : ℝ) :
      Complex.exp (((-2*π*x*v : ℝ) : ℂ)*Complex.I) *
        (Icc (0:ℝ) 1).indicator (damp a) x =
      (Icc (0:ℝ) 1).indicator
        (fun x : ℝ => Complex.exp (param a v*(x:ℂ))*((Real.sin (π*x)^2 : ℝ):ℂ)) x := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      unfold damp param step
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [indicator_of_notMem hx]
  simp_rw [h]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact compact_laplace _ (by simpa [param_re] using ha)

end GBLinnikMajorAnalyticFourierTaper

#print axioms GBLinnikMajorAnalyticFourierTaper.fourierTaper_eq
