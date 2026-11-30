import GBLinnikMajorAnalyticCompactOddError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Filter Finset
namespace GBLinnikMajorAnalyticCompactNormalization
open GBLinnikMajorAnalyticCompactOddError GBLinnikMajorAnalyticCompactTwins
open GBLinnikMajorAnalyticCompactPrimePower (oddPrime)
open GBLinnikMajorAnalyticCompactGauss (wave_add_arg)
open GBLinnikFourier
open GBLinnikMajorAnalyticWindow
noncomputable section

def pp (N : ℕ) : ℝ := 1.4262*Real.log (N:ℝ)*√(N:ℝ)

/-- The whole-circle prime-power correction is charged exactly once in the
odd-prime major-arc budget, in the frozen 2E₂=3N/4 normalization. -/
theorem charge_prime_powers {N : ℕ} (hN : 4≤N)
    (B : Set ℝ) (hB : MeasurableSet B) {t : ℝ} (hsub : B⊆Ioc t (t+1))
    (M : ℝ→ℂ) (Me : Measurable M) {A : ℝ} (hA : 0≤A)
    (hI : IntegrableOn (fun β => ‖oddLambda N β-M β‖^2) B)
    (hAna : √(∫ β in B, ‖oddLambda N β-M β‖^2) ≤ A) :
    √((∫ β in B, ‖oddPrime N β-M β‖^2)/((3/4:ℝ)*N)) ≤
       (A+√(pp N))/√((3/4:ℝ)*N) := by
  let μ := (volume : Measure ℝ).restrict B
  let f (β : ℝ) : ℝ := ‖oddLambda N β-M β‖
  let g (β : ℝ) : ℝ := ‖oddPrimeError N β‖
  let h (β : ℝ) : ℝ := ‖oddPrime N β-M β‖
  have hG : Continuous (oddPrimeError N) := by
    unfold oddPrimeError
    apply continuous_finsetSum
    intro n _
    have hw : Continuous (GBLinnikFourier.wave (n:ℤ)) := by unfold GBLinnikFourier.wave; fun_prop
    exact continuous_const.mul hw
  have hGI : IntegrableOn (fun β => (g β)^2) (Ioc t (t+1)) :=
    (hG.norm.pow 2).intervalIntegrable (μ:=volume) t (t+1) |>.1
  have hB' : Integrable (fun β => (g β)^2) μ := hGI.mono_set hsub
  have ff : AEStronglyMeasurable f μ := by
    have hF := Real.continuous_sqrt.comp_aestronglyMeasurable hI.aestronglyMeasurable
    simpa only [Function.comp_apply,Real.sqrt_sq (norm_nonneg _)] using hF
  have hfm := (memLp_two_iff_integrable_sq_norm ff).2 (by
    simp only [f,Real.norm_of_nonneg (norm_nonneg _)]
    exact hI)
  have hgm := (memLp_two_iff_integrable_sq_norm ((hG.norm).aestronglyMeasurable (μ:=μ))).2
    (by simpa only [g,Real.norm_of_nonneg (norm_nonneg _)] using hB')
  have hT := l2_add_le (μ:=μ) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hfm hgm
  have hSum : Integrable (fun β => (f β+g β)^2) μ := by
    have hh := hfm.add hgm
    have hh' : ∀ β, 0≤f β+g β := fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa only [Pi.add_apply,f,g,Real.norm_of_nonneg (hh' _)] using
      (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh
  have hPoint (β : ℝ) : h β≤f β+g β := by
    have he := odd_error_identity N β
    have hE : oddPrime N β-M β = (oddLambda N β-M β)-oddPrimeError N β := by rw [← he]; ring
    unfold h f g
    rw [hE]
    exact norm_sub_le _ _
  have hh : l2 μ h ≤ l2 μ (fun β => f β+g β) := by
    unfold l2
    apply Real.sqrt_le_sqrt
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hSum (ae_of_all _ fun β =>
      pow_le_pow_left₀ (norm_nonneg _) (hPoint β) 2)
  have hp : l2 μ g ≤ √(pp N) := by
    unfold l2 pp
    apply Real.sqrt_le_sqrt
    have hv := oddPrimeError_energy hN
    have hper : Function.Periodic (fun β => (g β)^2) 1 := by
      intro β
      unfold g oddPrimeError
      simp_rw [wave_add_arg]
      have h1 (n : ℕ) : wave (n:ℤ) 1 = 1 := by
        unfold wave
        have he : (2:ℂ)*(Real.pi:ℂ)*Complex.I*((n:ℤ):ℂ)*((1:ℝ):ℂ) =
            ((n:ℤ):ℂ)*(2*↑Real.pi*Complex.I) := by push_cast; ring
        rw [he,Complex.exp_int_mul_two_pi_mul_I]
      simp_rw [h1,mul_one]
    rw [intervalIntegral.integral_of_le zero_le_one] at hv
    have he := hper.intervalIntegral_add_eq t 0
    rw [intervalIntegral.integral_of_le (show t≤t+1 by linarith),zero_add,
      intervalIntegral.integral_of_le zero_le_one] at he
    exact (setIntegral_mono_set hGI (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hsub)).trans (he.trans_le hv)
  have h0 : 0<((3/4:ℝ)*N) := by
    have h'' : 0<N := by omega
    have h' : (0:ℝ)<N := by exact_mod_cast h''
    positivity
  rw [Real.sqrt_div (integral_nonneg (fun _ => sq_nonneg _))]
  exact div_le_div_of_nonneg_right (hh.trans (hT.trans (add_le_add hAna hp))) (Real.sqrt_nonneg _)

end
end GBLinnikMajorAnalyticCompactNormalization
#print axioms GBLinnikMajorAnalyticCompactNormalization.charge_prime_powers
