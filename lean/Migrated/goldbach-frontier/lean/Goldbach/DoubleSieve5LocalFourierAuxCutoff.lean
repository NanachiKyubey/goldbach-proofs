import Goldbach.DoubleSieve5LocalFourierAuxPhase
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A logarithmic interval cutoff formed by convolving with one scaled bump. -/

namespace Goldbach.DoubleSieve5LocalFourier

open MeasureTheory Set
open scoped ContDiff Convolution FourierTransform Interval SchwartzMap

noncomputable section

private def unitBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def unitKernel (z : ℝ) : ℂ := (unitBump.normed volume z : ℝ)

private theorem unitKernel_smooth : ContDiff ℝ ∞ unitKernel :=
  Complex.ofRealCLM.contDiff.comp unitBump.contDiff_normed

private theorem unitKernel_support : HasCompactSupport unitKernel :=
  unitBump.hasCompactSupport_normed.mono (fun _ hz => by simpa [unitKernel] using hz)

private def intervalIndicator (a b : ℝ) : ℝ → ℂ :=
  (Ioc a b).indicator (fun _ => 1)

private theorem intervalIndicator_integrable (a b : ℝ) : Integrable (intervalIndicator a b) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  have h : volume (Ioc a b) < ⊤ := (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  exact integrableOn_const (hs := h.ne)

private theorem intervalIndicator_support (a b : ℝ) : HasCompactSupport (intervalIndicator a b) :=
  HasCompactSupport.intro isCompact_Icc (fun z hz =>
    indicator_of_notMem (fun h : z ∈ Ioc a b => hz (Ioc_subset_Icc_self h)) _)

private def scaledKernel (σ z : ℝ) : ℂ := (σ⁻¹ : ℝ) * unitKernel (σ⁻¹ * z)

private theorem scaledKernel_norm {σ : ℝ} (hσ : 0 < σ) (z : ℝ) :
    ‖scaledKernel σ z‖ = σ⁻¹ * unitBump.normed volume (σ⁻¹ * z) := by
  simp only [scaledKernel, unitKernel, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hσ.le) (unitBump.nonneg_normed _))

private theorem scaledKernel_zero {σ : ℝ} (hσ : 0 < σ) {z : ℝ} (hz : σ ≤ |z|) :
    scaledKernel σ z = 0 := by
  have hwn : σ⁻¹ * z ∉ Function.support (unitBump.normed volume) := by
    rw [unitBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos (inv_pos.mpr hσ)]
    change ¬σ⁻¹ * |z| < 1
    rw [← div_eq_inv_mul, div_lt_iff₀ hσ, one_mul]
    exact not_lt.mpr hz
  have hw0 : unitBump.normed volume (σ⁻¹ * z) = 0 := Function.notMem_support.mp hwn
  simp only [scaledKernel, unitKernel, hw0, Complex.ofReal_zero, mul_zero]

private theorem scaledKernel_smooth (σ : ℝ) : ContDiff ℝ ∞ (scaledKernel σ) :=
  contDiff_const.mul (unitKernel_smooth.comp (contDiff_const.mul contDiff_id))

private theorem scaledKernel_support {σ : ℝ} (hσ : 0 < σ) : HasCompactSupport (scaledKernel σ) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -σ) (b := σ))
  intro z hz
  exact scaledKernel_zero hσ (le_of_lt (by simpa only [mem_Icc, ← abs_le, not_le] using hz))

private theorem scaledKernel_norm_integral {σ : ℝ} (hσ : 0 < σ) : ∫ t, ‖scaledKernel σ t‖ = 1 := by
  simp_rw [scaledKernel_norm hσ, integral_const_mul, Measure.integral_comp_inv_mul_left,
    unitBump.integral_normed, abs_of_pos hσ, smul_eq_mul, mul_one, inv_mul_cancel₀ hσ.ne']

private theorem scaledKernel_integral {σ : ℝ} (hσ : 0 < σ) : ∫ t, scaledKernel σ t = 1 := by
  have h (t : ℝ) : scaledKernel σ t = ((‖scaledKernel σ t‖ : ℝ) : ℂ) := by
    rw [scaledKernel_norm hσ, Complex.ofReal_mul]
    rfl
  calc
    _ = ∫ t, ((‖scaledKernel σ t‖ : ℝ) : ℂ) := integral_congr_ae (.of_forall h)
    _ = _ := by rw [integral_complex_ofReal, scaledKernel_norm_integral hσ, Complex.ofReal_one]

/-- The smoothed characteristic function of an interval, at smoothing radius σ. -/
def logIntervalCutoff (σ a b : ℝ) (hσ : 0 < σ) : 𝓢(ℝ, ℂ) :=
  ((intervalIndicator_support a b).convolution (ContinuousLinearMap.mul ℝ ℂ)
      (scaledKernel_support hσ)).toSchwartzMap
    ((scaledKernel_support hσ).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      (intervalIndicator_integrable a b).locallyIntegrable (scaledKernel_smooth σ))

private theorem logIntervalCutoff_integral (σ a b z : ℝ) (hσ : 0 < σ) :
    logIntervalCutoff σ a b hσ z = ∫ t, intervalIndicator a b (z - t) * scaledKernel σ t := by
  exact convolution_eq_swap (ContinuousLinearMap.mul ℝ ℂ)

theorem logIntervalCutoff_norm_le (σ a b z : ℝ) (hσ : 0 < σ) :
    ‖logIntervalCutoff σ a b hσ z‖ ≤ 1 := by
  let f := fun t : ℝ => intervalIndicator a b (z - t)
  have hf : Measurable f := (measurable_const.indicator measurableSet_Ioc).comp (measurable_const.sub measurable_id)
  have hF (t : ℝ) : ‖f t‖ ≤ 1 := by
    by_cases ht : z - t ∈ Ioc a b <;> simp [f, intervalIndicator, ht]
  have hi : Integrable (scaledKernel σ) :=
    (scaledKernel_smooth σ).continuous.integrable_of_hasCompactSupport (scaledKernel_support hσ)
  rw [logIntervalCutoff_integral σ a b z hσ]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← scaledKernel_norm_integral hσ]
  refine integral_mono (hi.bdd_mul hf.aestronglyMeasurable (.of_forall hF)).norm hi.norm ?_
  intro t
  change ‖f t * scaledKernel σ t‖ ≤ ‖scaledKernel σ t‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hF t)

theorem logIntervalCutoff_eq_one {σ a b z : ℝ} (hσ : 0 < σ) (ha : a + σ ≤ z) (hb : z ≤ b - σ) :
    logIntervalCutoff σ a b hσ z = 1 := by
  rw [logIntervalCutoff_integral, ← scaledKernel_integral hσ]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : |t| < σ
  · obtain ⟨ht₁, ht₂⟩ := abs_lt.mp ht
    have ht' : z - t ∈ Ioc a b := ⟨by linarith, by linarith⟩
    simp [intervalIndicator, ht']
  · rw [scaledKernel_zero hσ (not_lt.mp ht), mul_zero]

theorem logIntervalCutoff_eq_zero {σ a b z : ℝ} (hσ : 0 < σ) (hz : z ≤ a - σ ∨ b + σ ≤ z) :
    logIntervalCutoff σ a b hσ z = 0 := by
  rw [logIntervalCutoff_integral]
  apply integral_eq_zero_of_ae
  filter_upwards with t
  by_cases ht : |t| < σ
  · obtain ⟨ht₁, ht₂⟩ := abs_lt.mp ht
    have ht' : z - t ∉ Ioc a b := by
      intro H
      rcases hz with hz | hz <;> linarith [H.1, H.2]
    simp [intervalIndicator, ht']
  · rw [scaledKernel_zero hσ (not_lt.mp ht), mul_zero, Pi.zero_apply]

private theorem fourier_interval (a b ξ : ℝ) (hab : a ≤ b) :
    𝓕 (intervalIndicator a b) ξ = ∫ z in a..b, e (-(ξ * z)) := by
  rw [fourier_e, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ioc a b <;> simp [intervalIndicator, hz]

private theorem fourier_interval_length (a b ξ : ℝ) (hab : a ≤ b) :
    ‖𝓕 (intervalIndicator a b) ξ‖ ≤ b - a := by
  rw [fourier_interval a b ξ hab]
  simpa only [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z => e (-(ξ * z))) (a := a) (b := b)
      (C := 1) (fun _ _ => (ModelMajor.norm_e _).le))

private theorem fourier_interval_inv (a b ξ : ℝ) (hab : a ≤ b) (hξ : ξ ≠ 0) :
    ‖𝓕 (intervalIndicator a b) ξ‖ ≤ 1 / |ξ| := by
  let c : ℂ := ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I
  have hp : 0 < 2 * Real.pi := by positivity
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hp.ne' hξ))) Complex.I_ne_zero
  have hphase (z : ℝ) : e (-(ξ * z)) = Complex.exp (c * z) := by
    unfold e
    congr 1
    dsimp [c]
    push_cast
    ring
  rw [fourier_interval a b ξ hab, show (fun z : ℝ => e (-(ξ * z))) = _ from funext hphase,
    integral_exp_mul_complex hc, norm_div, ← hphase, ← hphase]
  have hnorm : ‖c‖ = 2 * Real.pi * |ξ| := by
    simp only [c, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_neg, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  rw [hnorm]
  calc
    _ ≤ 2 / (2 * Real.pi * |ξ|) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (norm_sub_le _ _).trans_eq (by rw [ModelMajor.norm_e, ModelMajor.norm_e]; norm_num)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (abs_pos.mpr hξ)]
      have hπ := Real.pi_gt_three
      nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith) (abs_nonneg ξ)]

private theorem fourier_scaledKernel (σ ξ : ℝ) (hσ : 0 < σ) :
    𝓕 (scaledKernel σ) ξ = 𝓕 unitKernel (σ * ξ) := by
  rw [fourier_e, fourier_e]
  have hphase (t : ℝ) : -(ξ * t) = -(σ * ξ * (σ⁻¹ * t)) := by field_simp
  rw [show (fun x => scaledKernel σ x * e (-(ξ * x))) =
      fun x => ((σ⁻¹ : ℝ) : ℂ) * (unitKernel (σ⁻¹ * x) * e (-(σ * ξ * (σ⁻¹ * x)))) from
    funext (fun x => by rw [hphase x]; exact mul_assoc _ _ _)]
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left
    (fun t => unitKernel t * e (-(σ * ξ * t))), abs_of_pos hσ, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hσ.ne', Complex.ofReal_one, one_mul]

private theorem fourier_logIntervalCutoff (σ a b ξ : ℝ) (hσ : 0 < σ) :
    𝓕 (logIntervalCutoff σ a b hσ : ℝ → ℂ) ξ =
      (𝓕 (intervalIndicator a b) ξ) * (𝓕 unitKernel (σ * ξ)) := by
  rw [← fourier_scaledKernel σ ξ hσ]
  exact Real.fourier_mul_convolution_eq (intervalIndicator_integrable a b)
    ((scaledKernel_smooth σ).continuous.integrable_of_hasCompactSupport (scaledKernel_support hσ)) ξ

private theorem fourier_unitKernel_bound (ξ : ℝ) : ‖𝓕 unitKernel ξ‖ ≤ 1 := by
  rw [← one_mul ξ, ← fourier_scaledKernel 1 ξ one_pos, fourier_e]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simpa only [norm_mul, ModelMajor.norm_e, mul_one] using scaledKernel_norm_integral one_pos

/-- The low and middle frequency bounds have constants independent of the smoothing radius. -/
theorem logIntervalCutoff_fourier_le (σ a b ξ : ℝ) (hσ : 0 < σ) (hab : a ≤ b) :
    ‖𝓕 (logIntervalCutoff σ a b hσ : ℝ → ℂ) ξ‖ ≤ b - a ∧
      (ξ ≠ 0 → ‖𝓕 (logIntervalCutoff σ a b hσ : ℝ → ℂ) ξ‖ ≤ 1 / |ξ|) := by
  rw [fourier_logIntervalCutoff σ a b ξ hσ, norm_mul]
  have h := mul_le_of_le_one_right (norm_nonneg (𝓕 (intervalIndicator a b) ξ))
    (fourier_unitKernel_bound (σ * ξ))
  exact ⟨h.trans (fourier_interval_length a b ξ hab), fun hξ => h.trans (fourier_interval_inv a b ξ hab hξ)⟩

/-- Product of the interval transform and Schwartz decay at the scaled frequency. -/
theorem logIntervalCutoff_fourier_tail (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ σ a b ξ : ℝ, ∀ hσ : 0 < σ, a ≤ b → ξ ≠ 0 →
      ‖𝓕 (logIntervalCutoff σ a b hσ : ℝ → ℂ) ξ‖ ≤ C / (σ ^ k * |ξ| ^ (k + 1)) := by
  let f := unitKernel_support.toSchwartzMap unitKernel_smooth
  let F : 𝓢(ℝ, ℂ) := 𝓕 f
  let C := SchwartzMap.seminorm ℝ k 0 F
  refine ⟨C, by positivity, fun σ a b ξ hσ hab hξ => ?_⟩
  have hF := SchwartzMap.norm_pow_mul_le_seminorm ℝ F k (σ * ξ)
  have hpos : 0 < σ ^ k * |ξ| ^ k := mul_pos (pow_pos hσ _) (pow_pos (abs_pos.mpr hξ) _)
  have hscaled : ‖𝓕 unitKernel (σ * ξ)‖ ≤ C / (σ ^ k * |ξ| ^ k) := by
    apply (le_div_iff₀ hpos).mpr
    change ‖𝓕 (⇑f) (σ * ξ)‖ * (σ ^ k * |ξ| ^ k) ≤ SchwartzMap.seminorm ℝ k 0 F
    simpa only [F, SchwartzMap.fourier_coe, Real.norm_eq_abs, abs_mul, abs_of_pos hσ, mul_pow, mul_comm] using hF
  rw [fourier_logIntervalCutoff σ a b ξ hσ, norm_mul]
  calc
    _ ≤ (1 / |ξ|) * (C / (σ ^ k * |ξ| ^ k)) :=
      mul_le_mul (fourier_interval_inv a b ξ hab hξ) hscaled (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

end

end Goldbach.DoubleSieve5LocalFourier
