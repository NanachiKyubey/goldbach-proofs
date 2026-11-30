import GBLinnikMGlobShiftComparison
import GBLinnikMajorAnalyticFourierPole

open MeasureTheory Set Real
open scoped FourierTransform
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
open GBLinnikMajorAnalyticLaplace (step)
open GBLinnikMajorAnalyticFourierTaper (param param_re taper)
open GBLinnikMajorAnalyticFourierTransfer (osc osc_norm)
noncomputable section

def taperOsc (d : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1, ((Real.sin (π*x)^2 : ℝ) : ℂ)*osc (d*x)

lemma centered_as_param {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    (θ v : ℝ) (r : ℚ) :
    centeredPole N (shifted N θ v) r =
      (((ArithmeticFunction.moebius r.den:ℂ)/(r.den.totient:ℂ))*(N:ℂ)) /
      param (6/5) ((N:ℝ)*(θ-(r:ℝ))+v) := by
  have hn := N_pos_real hN
  have hc : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold centeredPole pole shifted Yof poleArg param step
  push_cast
  have hEq : (6/5:ℂ) - 2*(π:ℂ)*Complex.I*((N:ℂ)*((θ:ℂ)-(r:ℂ))+(v:ℂ)) =
      (6/5:ℂ)*(1-2*(π:ℂ)*((N:ℂ)/(6/5))*((θ:ℂ)+(v:ℂ)/(N:ℂ)-(r:ℂ))*Complex.I) := by
    field_simp [hc]
    <;> ring
  rw [hEq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem centered_convolution_identity {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    (θ : ℝ) (r : ℚ) :
    (∫ v, kern v*centeredPole N (shifted N θ v) r) =
      (((ArithmeticFunction.moebius r.den:ℂ)/(r.den.totient:ℂ))*(N:ℂ)) *
       taperOsc ((N:ℝ)*(θ-(r:ℝ))) := by
  simp_rw [centered_as_param hN θ]
  let A : ℂ := ((ArithmeticFunction.moebius r.den:ℂ)/(r.den.totient:ℂ))*(N:ℂ)
  let d := (N:ℝ)*(θ-(r:ℝ))
  have h (v : ℝ) : kern v*(A/param (6/5) (d+v)) = A*(kern v/param (6/5) (d+v)) := by ring
  change (∫ v, kern v*(A/param (6/5) (d+v))) = A*taperOsc d
  simp_rw [h]
  rw [integral_const_mul]
  simp_rw [← GBLinnikMajorAnalyticCompactTransfer.fourier_eq_factored_kernel (6/5) _ (by norm_num)]
  rw [GBLinnikMajorAnalyticFourierPole.principal_pole (6/5) (by norm_num)]
  rfl

lemma taperOsc_half (d : ℝ) : ‖taperOsc d‖ ≤ (1/2:ℝ) := by
  unfold taperOsc
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ)≤1)).trans_eq
  have hn (x : ℝ) : ‖((Real.sin (π*x)^2 : ℝ):ℂ) * osc (d*x)‖ = Real.sin (π*x)^2 := by
    rw [norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.sin (π*x)))]
  simp_rw [hn]
  have hI := intervalIntegral.smul_integral_comp_mul_left
    (f:=fun x : ℝ => Real.sin x ^ 2) (a:=0) (b:=1) π
  rw [smul_eq_mul,mul_zero,mul_one,integral_sin_sq] at hI
  simp only [Real.sin_zero,Real.sin_pi,zero_mul,sub_zero] at hI
  apply mul_left_cancel₀ Real.pi_ne_zero
  rw [hI]
  ring

theorem centered_convolution_large {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {θ : ℝ} {r : ℚ} {Q0 : ℝ} (hQ0 : 0<Q0) (hr : Q0 ≤ r.den)
    (hcap : r.den ≤ 2^50) :
    ‖∫ v, kern v*centeredPole N (shifted N θ v) r‖ ≤ 7*(N:ℝ)/(2*Q0) := by
  have hμ : |(ArithmeticFunction.moebius r.den:ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=r.den))
  have hq : 0<(r.den:ℝ) := Nat.cast_pos.mpr r.pos
  have hφ : 0<(r.den.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr r.pos)
  have hR := LinnikTotientBound.ratio_le_seven r.pos hcap
  have hN₀ := (N_pos_real hN).le
  rw [centered_convolution_identity hN, norm_mul,norm_mul,norm_div,Complex.norm_intCast,
    Complex.norm_natCast,Complex.norm_natCast]
  calc
    _ ≤ (1/(r.den.totient:ℝ))*(N:ℝ)*(1/2:ℝ) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hμ hφ.le) hN₀) (taperOsc_half _) (norm_nonneg _) (by positivity)
    _ = ((r.den:ℝ)/(r.den.totient:ℝ))*((N:ℝ)/(2*r.den)) := by field_simp
    _ ≤ 7 * ((N:ℝ)/(2*Q0)) := by
      have hh := div_le_div_of_nonneg_left hN₀ (show 0<2*Q0 by positivity)
        (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤2))
      exact mul_le_mul hR hh (by positivity) (by norm_num)
    _ = _ := by ring

#print axioms centered_convolution_identity
#print axioms taperOsc_half
#print axioms centered_convolution_large
end
end GBLinnikMGlobPointwise
