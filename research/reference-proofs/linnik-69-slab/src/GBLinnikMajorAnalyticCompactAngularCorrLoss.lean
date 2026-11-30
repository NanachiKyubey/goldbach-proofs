import GBLinnikMajorAnalyticCompactAngularRamanujan
import GBLinnikMajorAnalyticCompactBetaTwoSided

open MeasureTheory Finset
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikCircle GBLinnikFourier GBLinnikMajor
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactSineEnergy (model_energy)
open GBLinnikMajorAnalyticCompactBetaTwoSided (disc_square_even)
open GBLinnikMajorAnalyticCompactPrimePower (wave_conj)

noncomputable section
set_option maxHeartbeats 800000

lemma rho_period (N : ℕ) (hN : 0<N) : Function.Periodic (rho N) 1 := by
  intro β
  unfold rho
  rw [discreteMain_model hN,discreteMain_model hN,model_period_one]

lemma rho_real_transform_nat {N : ℕ} (hN : 0<N) (r : ℕ) :
    (rhoTransform N (r:ℤ)).re =
      (∫ β in (0:ℝ)..1, ‖modelSpectrum N β‖^2*(wave (r:ℤ) β).re)/((3:ℝ)*N/8) := by
  let g : ℝ→ℂ := fun β => (rho N β:ℂ)*wave (r:ℤ) β
  have hp : Function.Periodic g 1 := by
    intro β
    unfold g
    rw [rho_period N hN β,wave_period_one _ β]
  have hT := hp.intervalIntegral_add_eq (-(1/2:ℝ)) 0
  norm_num at hT
  unfold rhoTransform
  change ((∫ β in -(1/2:ℝ)..1/2,g β)/((3:ℝ)*N/8:ℝ)).re=_
  rw [hT,Complex.div_ofReal_re]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num)]
  have hC : Continuous g := by
    unfold g
    apply (Complex.continuous_ofReal.comp (rho_continuous N)).mul
    unfold wave
    fun_prop
  have hint : IntegrableOn g (Set.Ioc (0:ℝ) 1) :=
    (hC.integrableOn_Icc (μ:=volume)).mono_set Set.Ioc_subset_Icc_self
  have he := integral_re hint
  simp only [RCLike.re_eq_complex_re] at he
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro β _
  unfold g rho
  dsimp only
  rw [discreteMain_model hN]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- Exact discrete taper correction per frequency. This is the analytic
loss applied before the certified arithmetic sum over Ramanujan coefficients. -/
theorem rho_correlation_loss {N : ℕ} (hN : 2<N) (r : ℕ) :
    0≤1-(rhoTransform N (r:ℤ)).re ∧
      1-(rhoTransform N (r:ℤ)).re≤2*Real.pi^2*(r:ℝ)^2/(3*(N:ℝ)^2) := by
  have hn : 0<N := by omega
  have hD : 0<((3:ℝ)*N/8) := by positivity
  rw [rho_real_transform_nat hn]
  let f : ℝ→ℝ := fun β => 1-(wave (r:ℤ) β).re
  have hg : Continuous (fun β => wave (r:ℤ) β) := by unfold wave; fun_prop
  have hf : Continuous f := continuous_const.sub (Complex.continuous_re.comp hg)
  have hv : Continuous (fun β => ‖modelSpectrum N β‖^2) := (modelSpectrum_cont hn).norm.pow 2
  have hM : (∫ β in (0:ℝ)..1, ‖modelSpectrum N β‖^2)=((3:ℝ)*N/8) := by
    simp_rw [← discreteMain_model hn]
    exact model_energy hN
  have he : 1-(∫ β in (0:ℝ)..1, ‖modelSpectrum N β‖^2*(wave (r:ℤ) β).re)/((3:ℝ)*N/8) =
      modelMean N f := by
    unfold modelMean f
    simp_rw [mul_sub,mul_one]
    have hi : IntervalIntegrable (fun β => ‖modelSpectrum N β‖^2*(wave (r:ℤ) β).re) volume 0 1 :=
      (hv.mul (Complex.continuous_re.comp hg)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable _ _) hi,hM]
    field_simp
  rw [he]
  have h0 (β : ℝ) : 0≤f β := by
    unfold f
    rw [one_sub_re_wave_half]
    positivity
  have ht := transfer_mean hN (B:=(r:ℝ)^2/2) (by positivity) hf (by
    intro β
    unfold f
    rw [one_sub_re_wave_half]
    have h := pow_le_pow_left₀ (norm_nonneg _) (wave_diff_le r β) 2
    nlinarith only [h])
  constructor
  · unfold modelMean
    exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num)
       (fun β _ => mul_nonneg (sq_nonneg _) (h0 β))) hD.le
  · exact ht.trans_eq (by ring)

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.rho_correlation_loss
