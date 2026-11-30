import GBLinnikMajorAnalyticBochnerKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace GBLinnikMajorAnalyticCriticalGamma
open Complex
open scoped ComplexConjugate

noncomputable def rho (γ : ℝ) : ℂ := (1/2 : ℂ) + (γ:ℂ)*I

theorem rho_re (γ : ℝ) : (rho γ).re = 1/2 := by
  simp [rho,add_re,mul_re]

theorem rho_im (γ : ℝ) : (rho γ).im = γ := by
  simp [rho,add_im,mul_im]

theorem rho_reflect (γ : ℝ) : conj (rho γ) = 1-rho γ := by
  apply Complex.ext <;> simp [rho_re,rho_im,sub_re,sub_im]; norm_num

theorem sin_rho (γ : ℝ) : Complex.sin ((Real.pi:ℂ)*rho γ) =
    ((Real.cosh (Real.pi*γ)):ℂ) := by
  have h : (Real.pi:ℂ)*rho γ = ((Real.pi*γ:ℝ):ℂ)*I+(Real.pi:ℂ)/2 := by
    unfold rho
    push_cast
    ring
  rw [h,Complex.sin_add_pi_div_two,Complex.cos_mul_I,Complex.ofReal_cosh]

theorem gamma_norm_sq (γ : ℝ) : ‖Gamma (rho γ)‖^2 =
    Real.pi / Real.cosh (Real.pi*γ) := by
  have h := Gamma_mul_Gamma_one_sub (rho γ)
  rw [← rho_reflect, Gamma_conj, mul_conj, Complex.normSq_eq_norm_sq, sin_rho] at h
  rw [← Complex.ofReal_div] at h
  exact Complex.ofReal_injective h

theorem gammaKernel_norm_sq {z : ℂ} (hz : z ≠ 0) (γ : ℝ) :
    ‖Gamma (rho γ) * z^(-rho γ)‖^2 =
      (Real.pi / Real.cosh (Real.pi*γ)) *
        (‖z‖⁻¹ * Real.exp (2*z.arg*γ)) := by
  rw [norm_mul,mul_pow,gamma_norm_sq,norm_cpow_of_ne_zero hz,neg_re,neg_im,rho_re,rho_im,mul_neg,
    Real.exp_neg,div_inv_eq_mul,mul_pow,← Real.exp_nat_mul]
  congr 2
  · rw [← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
    norm_num [Real.rpow_neg_one]
  · congr 1
    push_cast
    ring

/-- Separates the exact oscillatory frequency γ in the log-radius variable
from the nonoscillatory amplitude and the common phase. -/
theorem gammaKernel_factor {z : ℂ} (hz : z ≠ 0) (γ : ℝ) :
    Gamma (rho γ) * z^(-rho γ) =
      (Complex.exp (-(z.arg:ℂ)*I/2) *
       Complex.exp (-(Real.log ‖z‖:ℂ)/2)) *
      (Gamma (rho γ) * Complex.exp (((γ*z.arg : ℝ):ℂ))) *
      Complex.exp (-((γ*Real.log ‖z‖ : ℝ):ℂ)*I) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.log]
  have he : ((Real.log ‖z‖:ℂ)+(z.arg:ℂ)*I) * (-rho γ) =
      (-(z.arg:ℂ)*I/2 + -(Real.log ‖z‖:ℂ)/2) +
      (((γ*z.arg : ℝ):ℂ) + (-((γ*Real.log ‖z‖ : ℝ):ℂ)*I)) := by
    unfold rho
    push_cast
    linear_combination -((z.arg:ℂ)*(γ:ℂ))*Complex.I_sq
  rw [he, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  ring

end GBLinnikMajorAnalyticCriticalGamma
#print axioms GBLinnikMajorAnalyticCriticalGamma.gammaKernel_norm_sq

#print axioms GBLinnikMajorAnalyticCriticalGamma.gammaKernel_factor
