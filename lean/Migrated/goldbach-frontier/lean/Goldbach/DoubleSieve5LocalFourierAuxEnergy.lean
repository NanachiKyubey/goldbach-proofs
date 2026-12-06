import Goldbach.DoubleSieve5LocalFourierAuxPhase
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Fourier inversion and the Plancherel estimate after returning from logarithmic coordinates. -/

namespace Goldbach.DoubleSieve5LocalFourier

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology

noncomputable section

private def ratioBump : ContDiffBump (65 / 32 : ℝ) where
  rIn := 2
  rOut := 129 / 64
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem ratioBump_range {y : ℝ} (hy : ratioBump y ≠ 0) : 1 / 64 ≤ y ∧ y ≤ 5 := by
  have h : y ∈ Metric.ball (65 / 32 : ℝ) ratioBump.rOut :=
    ratioBump.support_eq ▸ (show y ∈ Function.support ratioBump from hy)
  have ha : |y - 65 / 32| < 129 / 64 := by
    simpa only [Metric.mem_ball, Real.dist_eq, ratioBump] using h
  constructor <;> linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2]

/-- Logarithmic test cutoff, equal to one throughout the physical support. -/
def logCutoff (z : ℝ) : ℂ := ratioBump (Real.exp z)

theorem logCutoff_one {z : ℝ} (hz : Real.exp z ∈ Icc (1 / 16 : ℝ) 4) : logCutoff z = 1 := by
  unfold logCutoff
  rw [ratioBump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |Real.exp z - (65 / 32 : ℝ)| ≤ 2
  exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem logCutoff_smooth : ContDiff ℝ ∞ logCutoff :=
  Complex.ofRealCLM.contDiff.comp (ratioBump.contDiff.comp Real.contDiff_exp)

theorem logCutoff_support : HasCompactSupport logCutoff := by
  refine HasCompactSupport.intro (isCompact_Icc (a := Real.log (1 / 64)) (b := Real.log 5)) ?_
  intro z hz
  by_contra! h
  have hr := ratioBump_range (by simpa [logCutoff] using h)
  have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 64) hr.1
  have hhi := Real.log_le_log (Real.exp_pos _) hr.2
  rw [Real.log_exp] at hlo hhi
  exact hz ⟨hlo, hhi⟩

/-- The test for an additive frequency in logarithmic coordinates. -/
def logTest (w : ℝ) : 𝓢(ℝ, ℂ) := by
  let f : ℝ → ℂ := fun z => logCutoff z * e (w * Real.exp z)
  have h : ContDiff ℝ ∞ f :=
    logCutoff_smooth.mul (contDiff_e.comp (by fun_prop : ContDiff ℝ ∞ (fun z => w * Real.exp z)))
  exact (show HasCompactSupport f from logCutoff_support.mul_right).toSchwartzMap h

@[simp] theorem logTest_apply (w z : ℝ) : logTest w z = logCutoff z * e (w * Real.exp z) := rfl

private def frequencyBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- A frequency cutoff supported on `[-2H,2H]` and equal to one on `[-H,H]`. -/
def frequencyCutoff (H t : ℝ) : ℝ := frequencyBump (t / H)

theorem frequencyCutoff_nonneg (H t : ℝ) : 0 ≤ frequencyCutoff H t := frequencyBump.nonneg

theorem frequencyCutoff_le_one (H t : ℝ) : frequencyCutoff H t ≤ 1 := frequencyBump.le_one

theorem frequencyCutoff_one {H t : ℝ} (hH : 0 < H) (ht : |t| ≤ H) : frequencyCutoff H t = 1 := by
  apply frequencyBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hH]
  exact (div_le_one hH).2 ht

theorem frequencyCutoff_zero {H t : ℝ} (hH : 0 < H) (ht : 2 * H ≤ |t|) : frequencyCutoff H t = 0 := by
  apply frequencyBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hH]
  exact (le_div_iff₀ hH).2 ht

def lowFrequency {M : ℝ → ℂ} (hM : ContDiff ℝ ∞ M) {H : ℝ} (hH : 0 < H) : 𝓢(ℝ, ℂ) := by
  let f := fun t => (frequencyCutoff H t : ℂ) * M t
  have hs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * H)) (b := 2 * H)) ?_
    intro t ht
    have ht' : 2 * H ≤ |t| := by
      by_contra! h
      exact ht (abs_le.mp h.le)
    simp [f, frequencyCutoff_zero hH ht']
  have hc : ContDiff ℝ ∞ (fun t => (frequencyCutoff H t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (frequencyBump.contDiff.comp (by fun_prop))
  exact hs.toSchwartzMap (hc.mul hM)

@[simp] theorem lowFrequency_apply {M : ℝ → ℂ} (hM : ContDiff ℝ ∞ M) {H : ℝ} (hH : 0 < H)
    (t : ℝ) : lowFrequency hM hH t = (frequencyCutoff H t : ℂ) * M t := rfl

theorem square_integrable (R : 𝓢(ℝ, ℂ)) : Integrable (fun z => ‖R z‖ ^ 2) :=
  (R.memLp (2 : ℕ) volume).integrable_norm_pow (by decide)

private theorem exp_substitution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ y in Ioi (0 : ℝ), f y) = ∫ z, Real.exp z • f (Real.exp z) := by
  have h := integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    (s := univ) MeasurableSet.univ (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
    Real.exp_injective.injOn f
  simpa only [image_univ, Real.range_exp, setIntegral_univ, abs_of_pos (Real.exp_pos _)] using h

private def ratioDensity (R : 𝓢(ℝ, ℂ)) (y : ℝ) : ℂ := (ratioBump y : ℂ) * R (Real.log y) / y

private theorem ratioDensity_eq_zero (R : 𝓢(ℝ, ℂ)) (y : ℝ) (hy : y < 1 / 64) :
    ratioDensity R y = 0 := by
  have hb : ratioBump y = 0 := by by_contra! hb; exact hy.not_ge (ratioBump_range hb).1
  simp [ratioDensity, hb]

set_option backward.isDefEq.respectTransparency false in
private theorem ratioDensity_smooth (R : 𝓢(ℝ, ℂ)) : ContDiff ℝ ∞ (ratioDensity R) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)] with y hy
    exact ratioDensity_eq_zero R y hy
  · have hb : ContDiffAt ℝ ∞ (fun t : ℝ => ratioBump t / t) y :=
      ratioBump.contDiff.contDiffAt.div contDiffAt_id hy
    have hl : ContDiffAt ℝ ∞ Real.log y := Real.contDiffAt_log.mpr hy
    have hr : ContDiffAt ℝ ∞ (fun t : ℝ => R (Real.log t)) y := (R.smooth ⊤).contDiffAt.comp y hl
    have hEq : ratioDensity R = fun t => (ratioBump t / t) • R (Real.log t) := by
      funext t
      rw [ratioDensity, Complex.real_smul, Complex.ofReal_div]
      ring
    rw [hEq]
    exact hb.smul hr

private def ratioSchwartz (R : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := by
  have h : HasCompactSupport (ratioDensity R) := by
    refine HasCompactSupport.intro ratioBump.hasCompactSupport.isCompact fun y hy => ?_
    simp [ratioDensity, image_eq_zero_of_notMem_tsupport hy]
  exact h.toSchwartzMap (ratioDensity_smooth R)

private theorem ratio_fourier (R : 𝓢(ℝ, ℂ)) (w : ℝ) :
    (∫ z, R z * logTest w z) = 𝓕⁻ (ratioSchwartz R) w := by
  rw [SchwartzMap.fourierInv_coe, fourierInv_e]
  change _ = ∫ y, ratioDensity R y * e (w * y)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
    (f := fun y => ratioDensity R y * e (w * y))
    (fun y hy => by
      have hy' : y ≤ 0 := le_of_not_gt fun h => hy (mem_Ioi.mpr h)
      rw [ratioDensity_eq_zero R y (by linarith), zero_mul]),
    exp_substitution]
  congr 1
  funext z
  simp only [logTest_apply, logCutoff, ratioDensity, Real.log_exp, Complex.real_smul]
  have hn := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero z)
  field_simp [hn]

private theorem ratio_square (R : 𝓢(ℝ, ℂ)) :
    (∫ y, ‖ratioSchwartz R y‖ ^ 2) ≤ 64 * ∫ z, ‖R z‖ ^ 2 := by
  change (∫ y, ‖ratioDensity R y‖ ^ 2) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
    (f := fun y => ‖ratioDensity R y‖ ^ 2)
    (fun y hy => by
      have hy' : y ≤ 0 := le_of_not_gt fun h => hy (mem_Ioi.mpr h)
      simp [ratioDensity_eq_zero R y (by linarith)]),
    exp_substitution, ← integral_const_mul]
  have hEq (z : ℝ) : Real.exp z • ‖ratioDensity R (Real.exp z)‖ ^ 2 =
      (ratioBump (Real.exp z)) ^ 2 / Real.exp z * ‖R z‖ ^ 2 := by
    simp only [ratioDensity, Real.log_exp, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ratioBump.nonneg, abs_of_pos (Real.exp_pos _), smul_eq_mul]
    field_simp [Real.exp_ne_zero]
  simp_rw [hEq]
  have hBound (z : ℝ) : (ratioBump (Real.exp z)) ^ 2 / Real.exp z ≤ 64 := by
    by_cases hb : ratioBump (Real.exp z) = 0
    · simp [hb]
    · apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have h := (ratioBump_range hb).1
      nlinarith [ratioBump.nonneg (x := Real.exp z), ratioBump.le_one (x := Real.exp z)]
  refine integral_mono ?_ ((square_integrable R).const_mul 64) fun z =>
    mul_le_mul_of_nonneg_right (hBound z) (sq_nonneg _)
  have hc : Continuous (fun z => (ratioBump (Real.exp z)) ^ 2 / Real.exp z * ‖R z‖ ^ 2) :=
    (((ratioBump.continuous.comp Real.continuous_exp).pow 2).div Real.continuous_exp Real.exp_ne_zero).mul
      (R.continuous.norm.pow 2)
  refine ((square_integrable R).const_mul 64).mono' hc.aestronglyMeasurable (.of_forall ?_)
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hBound z) (sq_nonneg _)

/-- Global additive energy of the smoothed logarithmic density. -/
theorem log_test_energy (R : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    Integrable (fun β : ℝ => ‖∫ z, R z * logTest (X * β) z‖ ^ 2) ∧
    (∫ β : ℝ, ‖∫ z, R z * logTest (X * β) z‖ ^ 2) ≤ (64 / X) * ∫ z, ‖R z‖ ^ 2 := by
  simp_rw [ratio_fourier]
  refine ⟨(square_integrable (𝓕⁻ (ratioSchwartz R))).comp_mul_left' hX.ne', ?_⟩
  have h := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ (ratioSchwartz R))
  rw [FourierTransform.fourier_fourierInv_eq] at h
  change (∫ β, (fun t => ‖𝓕⁻ (ratioSchwartz R) t‖ ^ 2) (X * β)) ≤ _
  rw [Measure.integral_comp_mul_left (fun t => ‖𝓕⁻ (ratioSchwartz R) t‖ ^ 2) X,
    smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr hX.le), ← h]
  calc
    _ ≤ X⁻¹ * (64 * ∫ z, ‖R z‖ ^ 2) := mul_le_mul_of_nonneg_left (ratio_square R) (by positivity)
    _ = _ := by ring

end

end Goldbach.DoubleSieve5LocalFourier
