import GBLinnikMajorAnalyticFourierL1
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Finset Real
open scoped FourierTransform
namespace GBLinnikMajorAnalyticFourierTransfer
open GBLinnikMajorAnalyticLaplace GBLinnikMajorAnalyticFourierTaper

noncomputable def osc (x : ℝ) : ℂ := Complex.exp (step * (x : ℂ))

theorem osc_norm (x : ℝ) : ‖osc x‖ = 1 := by
  unfold osc step
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem inversion (a : ℝ) (ha : 0 < a) (x : ℝ) :
    ∫ v, 𝓕 (taper a) v * osc (v*x) = taper a x := by
  have h := (taper_integrable a).fourierInv_fourier_eq
    (GBLinnikMajorAnalyticFourierL1.l1 a ha) (taper_continuous a).continuousAt (v:=x)
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul,mul_comm]
  unfold osc step
  push_cast
  congr 2
  ring

noncomputable def damped (a : ℝ) (N : ℕ) (b : ℕ → ℂ) (δ : ℝ) (n : ℕ) : ℂ :=
  b n * Complex.exp (-param a δ * ((n : ℝ)/N : ℝ))

theorem damped_norm (a : ℝ) (N : ℕ) (b : ℕ → ℂ) (δ : ℝ) (n : ℕ) :
    ‖damped a N b δ n‖ = ‖b n‖ * Real.exp (-a*((n:ℝ)/N)) := by
  unfold damped
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,param_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.ofReal_re]

private theorem damped_add (a : ℝ) (N : ℕ) (b : ℕ → ℂ) (δ v : ℝ) (n : ℕ) :
    damped a N b (δ+v) n = osc (v*((n:ℝ)/N))*damped a N b δ n := by
  unfold damped osc
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  unfold param
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- Exact Fourier transfer from exponential smoothing to the compact taper, for all coefficient
sequences whose exponentially damped absolute values are summable. -/
theorem transfer_sum (a : ℝ) (ha : 0 < a) (N : ℕ) (b : ℕ → ℂ) (δ : ℝ)
    (hb : Summable fun n : ℕ => ‖b n‖ * Real.exp (-a*((n:ℝ)/N))) :
    (∫ v, 𝓕 (taper a) v * ∑' n : ℕ, damped a N b (δ+v) n) =
      ∑' n : ℕ, taper a ((n:ℝ)/N) * damped a N b δ n := by
  let F (n : ℕ) (v : ℝ) := (𝓕 (taper a) v * osc (v*((n:ℝ)/N))) * damped a N b δ n
  have hL := GBLinnikMajorAnalyticFourierL1.l1 a ha
  have hc (n : ℕ) : Continuous (fun v : ℝ => osc (v*((n:ℝ)/N))) := by unfold osc; fun_prop
  have hF (n : ℕ) : Integrable (F n) := by
    exact (hL.mul_bdd (c := 1) (hc n).aestronglyMeasurable (ae_of_all volume (fun v => le_of_eq (osc_norm _)))).mul_const _
  have hNorm (n : ℕ) : (∫ v, ‖F n v‖) =
      (∫ v, ‖𝓕 (taper a) v‖) * (‖b n‖ * Real.exp (-a*((n:ℝ)/N))) := by
    simp only [F,norm_mul,osc_norm,mul_one,damped_norm,integral_mul_const]
  have hS : Summable fun n : ℕ => ∫ v, ‖F n v‖ := by
    simp_rw [hNorm]
    exact hb.mul_left _
  have hInt (n : ℕ) : (∫ v, F n v) = taper a ((n:ℝ)/N) * damped a N b δ n := by
    unfold F
    rw [integral_mul_const,inversion a ha]
  have hsum : (∑' n : ℕ, ∫ v, F n v) = ∫ v, (∑' n : ℕ, F n v) :=
    integral_tsum_of_summable_integral_norm hF hS
  calc
    _ = (∫ v, (∑' n : ℕ, F n v)) := ?_
    _ = ∑' n : ℕ, ∫ v, F n v := hsum.symm
    _ = _ := tsum_congr hInt
  apply integral_congr_ae
  filter_upwards with v
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [damped_add]
  unfold F
  ring

end GBLinnikMajorAnalyticFourierTransfer

#print axioms GBLinnikMajorAnalyticFourierTransfer.transfer_sum
