import GBLinnikMajorAnalyticCompactQ1Phase
import GBLinnikMainModel

open MeasureTheory Finset Complex
namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikCircle GBLinnikFourier GBLinnikMajor GBLinnikSlabs
open GBLinnikPolyTaylor GBLinnikFullShiftLoss
open GBLinnikMajorAnalyticCompactRiemann (discreteMain)
open GBLinnikMajorAnalyticCompactGauss (wave_add_arg)
open GBLinnikMajorAnalyticCompactDiscrete (moebiusRatio)
open LinnikMajorIndex
noncomputable section

def circleWeight (N K d : ℕ) (β : ℝ) : ℂ :=
  shiftedPolynomial d (shiftSpectrum K β)*wave (-(N:ℤ)) β

lemma wave_neg_even_half {N : ℕ} (hE : Even N) : wave (-(N:ℤ)) (1/2)=1 := by
  obtain ⟨m,h⟩ := hE
  unfold wave
  rw [h]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I (-(m:ℤ)) using 1
  congr 1
  push_cast
  ring

lemma circleWeight_half {N : ℕ} (hE : Even N) (K d : ℕ) (β : ℝ) :
    circleWeight N K d (β+1/2)=circleWeight N K d β := by
  unfold circleWeight
  rw [shift_half, wave_add_arg, wave_neg_even_half hE, mul_one]

lemma circleWeight_continuous (N K d : ℕ) : Continuous (circleWeight N K d) := by
  have hg := shiftSpectrum_cont K
  unfold circleWeight shiftedPolynomial wave
  fun_prop

lemma circleWeight_one (N K d : ℕ) : Function.Periodic (circleWeight N K d) 1 := by
  intro β
  unfold circleWeight
  rw [shift_period_one,wave_period_one]

lemma Q1model_value {N : ℕ} (hN : 0<N) (hE : Even N) (K d : ℕ) :
    completeModel N 1 (circleWeight N K d) =
      2*(∫ β in -(1/2:ℝ)..1/2,
        shiftedPolynomial d (shiftSpectrum K β)*(‖modelSpectrum N β‖^2:ℝ)) := by
  have hcen := zero_and_half_in_indices (show 1≤1 by decide)
  have hs0 (b : Bool) (β : ℝ) : (atom N ((1,0),b) β)^2=(discreteMain N β)^2 := by
    have hc : moebiusRatio 1=1 := by norm_num [moebiusRatio]
    cases b <;> simp [atom,phase,hc]
  have he0 (β : ℝ) : modelIntegrand N (circleWeight N K d) ((1,0),false) β =
        shiftedPolynomial d (shiftSpectrum K β)*(‖modelSpectrum N β‖^2:ℝ) := by
    unfold modelIntegrand
    rw [hcen.2.2.1,Rat.cast_zero,zero_add,hs0,discreteMain_model hN]
    unfold circleWeight
    rw [mul_assoc,mul_comm (wave _ β) _,exact_model_phase hN]
  have he1 (β : ℝ) : modelIntegrand N (circleWeight N K d) ((1,0),true) β =
        shiftedPolynomial d (shiftSpectrum K β)*(‖modelSpectrum N β‖^2:ℝ) := by
    rw [← he0 β]
    unfold modelIntegrand
    rw [hcen.2.2.1,hcen.2.2.2,Rat.cast_zero,zero_add,hs0,hs0]
    push_cast
    rw [add_comm (1/2:ℝ) β,circleWeight_half hE]
  unfold completeModel
  rw [indices_one, Finset.sum_insert (by decide),Finset.sum_singleton]
  simp_rw [he0,he1]
  ring

def shiftLoss (K d : ℕ) (c : ℝ) : ℝ :=
  slope d * ((7:ℝ)*Real.pi^2*c^2/(18*((K-2:ℕ):ℝ))) +
  curvature d * ((49:ℝ)*Real.pi^2*c^2/(27*((K-2:ℕ):ℝ)^2))

theorem Q1model_lower {N K d : ℕ} (hN : 2<N) (hE : Even N) (hK : 4≤K)
    {c : ℝ} (hc : 0≤c) (hC : (2:ℝ)^K≤c*N) :
    1-shiftLoss K d c ≤ (completeModel N 1 (circleWeight N K d)).re/((3/4:ℝ)*N) := by
  have hN0 : 0<N := by omega
  rw [Q1model_value hN0 hE]
  let f : ℝ→ℂ := fun β => shiftedPolynomial d (shiftSpectrum K β)*(‖modelSpectrum N β‖^2:ℝ)
  have hPer : Function.Periodic f 1 := by
    intro β
    unfold f
    rw [shift_period_one,model_period_one]
  have hP := hPer.intervalIntegral_add_eq (-(1/2:ℝ)) 0
  norm_num at hP
  change _ ≤ (2*(∫ β in -(1/2:ℝ)..1/2,f β)).re/_
  rw [hP]
  have hfc : Continuous f := by
    have hg := shiftSpectrum_cont K
    have hM := modelSpectrum_cont hN0
    unfold f shiftedPolynomial
    fun_prop
  have hRe : (∫ β in (0:ℝ)..1, f β).re =
      ∫ β in (0:ℝ)..1, ‖modelSpectrum N β‖^2*(shiftedPolynomial d (shiftSpectrum K β)).re := by
    rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num)]
    have hin : IntegrableOn f (Set.Ioc (0:ℝ) 1) :=
      (hfc.integrableOn_Icc (μ:=volume)).mono_set Set.Ioc_subset_Icc_self
    have he := integral_re hin
    simp only [RCLike.re_eq_complex_re] at he
    rw [← he]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro β _
    unfold f
    simp only [RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  have hV : (∫ β in (0:ℝ)..1, ‖modelSpectrum N β‖^2)=(3:ℝ)*N/8 := by
    simp_rw [← discreteMain_model hN0]
    exact GBLinnikMajorAnalyticCompactSineEnergy.model_energy hN
  have hf (β : ℝ) : ‖modelSpectrum N β‖^2*(1-(shiftedPolynomial d (shiftSpectrum K β)).re) =
      ‖modelSpectrum N β‖^2-‖modelSpectrum N β‖^2*(shiftedPolynomial d (shiftSpectrum K β)).re := by ring
  have hLoss := exact_polynomial_mean_loss (d:=d) hN hK hc hC
  change modelMean N (fun β => 1-(shiftedPolynomial d (shiftSpectrum K β)).re) ≤ shiftLoss K d c at hLoss
  unfold modelMean at hLoss
  simp_rw [hf] at hLoss
  have h1 := ((modelSpectrum_cont hN0).norm.pow 2).intervalIntegrable (μ:=volume) 0 1
  change IntervalIntegrable (fun β => ‖modelSpectrum N β‖^2) volume 0 1 at h1
  have h2 : IntervalIntegrable (fun β => ‖modelSpectrum N β‖^2*(shiftedPolynomial d (shiftSpectrum K β)).re) volume 0 1 := by
    have hh : Continuous (fun β => (f β).re) := Complex.continuous_re.comp hfc
    apply Continuous.intervalIntegrable
    convert hh using 1
    funext β
    unfold f
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  rw [intervalIntegral.integral_sub h1 h2,hV,← hRe] at hLoss
  simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  have hPos : 0<((3:ℝ)*N/8) := by positivity
  apply (le_div_iff₀ (show 0<(3/4:ℝ)*N by positivity)).2
  have h3 := (div_le_iff₀ hPos).1 hLoss
  linarith only [h3]

end
end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.Q1model_lower
