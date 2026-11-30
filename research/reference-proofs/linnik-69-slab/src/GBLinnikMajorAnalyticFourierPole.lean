import GBLinnikMajorAnalyticFourierTransfer
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Real
open scoped FourierTransform
namespace GBLinnikMajorAnalyticFourierPole
open GBLinnikMajorAnalyticLaplace GBLinnikMajorAnalyticFourierTaper
  GBLinnikMajorAnalyticFourierTransfer

theorem expo_re (a v x : ℝ) : (-param a v * (x:ℂ)).re = -a*x := by
  rw [Complex.mul_re, Complex.neg_re, param_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem expo_combine (a δ v x : ℝ) :
    Complex.exp (-param a (δ+v) * (x:ℂ)) =
      osc (v*x) * Complex.exp (-param a δ * (x:ℂ)) := by
  unfold osc param
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem expo_integral (a : ℝ) (ha : 0 < a) (v : ℝ) :
    (∫ x in Ioi (0:ℝ), Complex.exp (-param a v * (x:ℂ))) = (param a v)⁻¹ := by
  have h : (-param a v).re < 0 := by simpa [Complex.neg_re,param_re] using neg_neg_of_pos ha
  rw [integral_exp_mul_complex_Ioi h]
  simp [div_eq_mul_inv]

theorem principal_pole (a : ℝ) (ha : 0 < a) (δ : ℝ) :
    (∫ v, 𝓕 (taper a) v / param a (δ+v)) =
      ∫ x in (0:ℝ)..1, ((Real.sin (π*x)^2 : ℝ) : ℂ) * osc (δ*x) := by
  let ν := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let F (v x : ℝ) := 𝓕 (taper a) v * Complex.exp (-param a (δ+v) * (x:ℂ))
  have hL := GBLinnikMajorAnalyticFourierL1.l1 a ha
  have hRe : Integrable (fun x : ℝ => Real.exp (-a*x)) ν :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) _
  have hProd : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod ν) := by
    have hDom := hL.norm.mul_prod hRe
    have hCont : Continuous (𝓕 (taper a)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (taper_integrable a)
    have hFc : Continuous (Function.uncurry F) := by
      change Continuous (fun t : ℝ × ℝ => 𝓕 (taper a) t.1 *
        Complex.exp (-param a (δ+t.1) * (t.2:ℂ)))
      unfold param
      fun_prop
    apply hDom.mono' hFc.aestronglyMeasurable
    filter_upwards with t
    change ‖𝓕 (taper a) t.1 * Complex.exp (-param a (δ+t.1) * (t.2:ℂ))‖ ≤
      ‖𝓕 (taper a) t.1‖ * Real.exp (-a*t.2)
    rw [norm_mul,Complex.norm_exp,expo_re]
  have hs := integral_integral_swap hProd
  dsimp [F, ν] at hs
  simp_rw [integral_const_mul, expo_integral a ha, ← div_eq_mul_inv] at hs
  rw [hs]
  simp_rw [expo_combine, ← mul_assoc, integral_mul_const,inversion a ha]
  change (∫ x in Ioi (0:ℝ), taper a x * Complex.exp (-param a δ * (x:ℂ))) = _
  have hCut (x : ℝ) :
      taper a x * Complex.exp (-param a δ * (x:ℂ)) =
        (Icc (0:ℝ) 1).indicator
          (fun x => ((Real.sin (π*x)^2 : ℝ) : ℂ)*osc (δ*x)) x := by
    unfold taper
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      unfold damp param osc
      have he : (((a*x:ℝ):ℂ) + -((a:ℂ)-step*(δ:ℂ))*(x:ℂ)) =
        step*((δ*x:ℝ):ℂ) := by push_cast; ring
      calc
        _ = ((Real.sin (π*x)^2 : ℝ) : ℂ) * (Complex.exp ((a*x:ℝ):ℂ) *
          Complex.exp (-((a:ℂ)-step*(δ:ℂ))*(x:ℂ))) := by ring
        _ = _ := by rw [← Complex.exp_add,he]
    · simp [indicator_of_notMem hx]
  simp_rw [hCut]
  rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hI : Icc (0:ℝ) 1 ∩ Ioi (0:ℝ) = Ioc (0:ℝ) 1 := by
    ext x
    simp only [mem_Icc,mem_inter_iff,mem_Ioi,mem_Ioc]
    constructor
    · rintro ⟨⟨_, h⟩,h'⟩; exact ⟨h',h⟩
    · exact fun ⟨h,h'⟩ => ⟨⟨h.le,h'⟩,h⟩
  rw [hI, intervalIntegral.integral_of_le zero_le_one]

end GBLinnikMajorAnalyticFourierPole

#print axioms GBLinnikMajorAnalyticFourierPole.principal_pole
