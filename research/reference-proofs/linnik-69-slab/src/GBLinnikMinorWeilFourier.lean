import GBLinnikMinorWeilAutocorr
import Mathlib.Analysis.Fourier.Convolution

open MeasureTheory Set
open scoped FourierTransform Convolution
namespace GBLinnikMinorWeilCos
open Real

noncomputable def pulseC (x : ℝ) : ℂ := (pulse x : ℂ)
noncomputable def corrC (x : ℝ) : ℂ := (corr x : ℂ)

theorem pulseC_integrable : Integrable pulseC := by
  have h : pulseC = (Icc (-(1/2:ℝ)) (1/2)).indicator (fun x => (cos (π*x):ℂ)) := by
    funext x
    unfold pulseC pulse
    by_cases hx : x ∈ Icc (-(1/2:ℝ)) (1/2)
    · rw [indicator_of_mem hx,indicator_of_mem hx]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,Complex.ofReal_zero]
  rw [h]
  exact ((Complex.continuous_ofReal.comp (continuous_cos.comp (continuous_const.mul continuous_id))).integrableOn_Icc).integrable_indicator measurableSet_Icc

attribute [local irreducible] Real.cos Real.sin

theorem pulse_fourier (r : ℝ) : 𝓕 pulseC (r/(2*π)) = (pulseHat r : ℂ) := by
  let E : ℝ → ℂ := fun x => Complex.exp (((-r*x:ℝ):ℂ)*Complex.I)*(cos (π*x):ℂ)
  have h (x : ℝ) :
      Complex.exp (↑(-2*π*x*(r/(2*π))) * Complex.I) • pulseC x =
        (Icc (-(1/2:ℝ)) (1/2)).indicator E x := by
    unfold pulseC pulse
    by_cases hx : x ∈ Icc (-(1/2:ℝ)) (1/2)
    · rw [indicator_of_mem hx,indicator_of_mem hx,smul_eq_mul]
      have hp := pi_ne_zero
      rw [show -2*π*x*(r/(2*π)) = -r*x by field_simp]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,Complex.ofReal_zero,smul_zero]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [h]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hE : Continuous E := by
    dsimp [E]
    fun_prop
  have hEN : Continuous (fun x => E (-x)) := hE.comp continuous_neg
  have hneg : (∫ x in (-(1/2:ℝ))..(0:ℝ), E x) = ∫ x in (0:ℝ)..(1/2:ℝ), E (-x) := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := (1/2:ℝ)) E).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hE.intervalIntegrable _ 0)
    (hE.intervalIntegrable 0 _), hneg, ← intervalIntegral.integral_add
    (hEN.intervalIntegrable 0 _) (hE.intervalIntegrable 0 _)]
  have hp (x : ℝ) : E (-x)+E x = ((2*(cos (π*x)*cos (r*x)):ℝ):ℂ) := by
    dsimp [E]
    rw [show -r * -x = r*x by ring, mul_neg π x, cos_neg,
      show -r*x = -(r*x) by ring, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      cos_neg, sin_neg]
    push_cast
    ring
  simp_rw [hp]
  rw [intervalIntegral.integral_ofReal]
  unfold pulseHat
  rw [← intervalIntegral.integral_const_mul]

theorem corrC_is_convolution (t : ℝ) :
    corrC t = 2 * (pulseC ⋆[ContinuousLinearMap.mul ℂ ℂ] pulseC) t := by
  unfold corrC corr MeasureTheory.convolution
  push_cast
  rw [← integral_complex_ofReal]
  congr 1
  have hm : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp hm
    (fun x : ℝ => ContinuousLinearMap.mul ℂ ℂ (pulseC x) (pulseC (t-x)))
  rw [← h]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp [pulseC]
  rw [pulse_even, show t - -x = x+t by ring]
  exact Complex.ofReal_mul _ _

/-- Exact correlation theorem in the manuscript's angular convention. -/
theorem corr_fourier (r : ℝ) : 𝓕 corrC (r/(2*π)) = (weilHat r : ℂ) := by
  let F := pulseC ⋆[ContinuousLinearMap.mul ℂ ℂ] pulseC
  have hc : corrC = fun x => 2*F x := funext corrC_is_convolution
  have h (w : ℝ) : 𝓕 (fun x => 2*F x) w = 2*(𝓕 F w) := by
    simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  rw [hc, h, show F = pulseC ⋆[ContinuousLinearMap.mul ℂ ℂ] pulseC by rfl,
    Real.fourier_mul_convolution_eq pulseC_integrable pulseC_integrable, pulse_fourier]
  unfold weilHat
  push_cast
  ring

/-- Physical-width compact autocorrelation: (W_V(t)=W_1(t/V)). -/
noncomputable def corrWidth (V t : ℝ) : ℂ := corrC (V⁻¹*t)

theorem corr_width_fourier (V r : ℝ) (hV : 0 < V) :
    𝓕 (corrWidth V) (r/(2*π)) = (weilHatWidth V r : ℂ) := by
  let g : ℝ → ℂ := fun x =>
    Complex.exp (↑(-2*π*x*(V*r/(2*π))) * Complex.I) • corrC x
  have h (x : ℝ) : Complex.exp (↑(-2*π*x*(r/(2*π)))*Complex.I) • corrWidth V x =
      g (V⁻¹*x) := by
    dsimp [corrWidth,g]
    have hp := pi_ne_zero
    have hv := hV.ne'
    rw [show -2*π*(V⁻¹*x)*(V*r/(2*π)) = -2*π*x*(r/(2*π)) by field_simp]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [h]
  rw [MeasureTheory.Measure.integral_comp_inv_mul_left g V, abs_of_pos hV]
  have hg : (∫ x, g x) = (weilHat (V*r):ℂ) := by
    rw [← corr_fourier, Real.fourier_real_eq_integral_exp_smul]
  rw [hg]
  unfold weilHatWidth
  push_cast
  exact Complex.real_smul

#print axioms corr_width_fourier
#print axioms pulse_fourier
#print axioms corr_fourier
end GBLinnikMinorWeilCos
