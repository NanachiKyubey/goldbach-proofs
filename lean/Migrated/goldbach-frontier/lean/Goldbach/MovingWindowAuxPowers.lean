import Goldbach.MovingWindowAuxGram

/-! The endpoint and derivative energies of finite sums over critical-line zeros. -/

namespace Goldbach.MovingWindow

open Finset MeasureTheory
open scoped Interval

noncomputable section

def zeroPrefix (Z : Finset ℂ) (w : ℂ → ℝ) (x : ℝ) : ℂ :=
  ∑ ρ ∈ Z, (w ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)

def zeroDensity (Z : Finset ℂ) (w : ℂ → ℝ) (x : ℝ) : ℂ :=
  ∑ ρ ∈ Z, (w ρ : ℂ) * (x : ℂ) ^ (ρ - 1)

theorem continuousOn_zeroPrefix (Z : Finset ℂ) (w : ℂ → ℝ) :
    ContinuousOn (zeroPrefix Z w) (Set.Ioi 0) :=
  continuousOn_finsetSum _ fun ρ _ => continuousOn_const.mul ((continuousOn_real_cpow ρ).div_const ρ)

theorem continuousOn_zeroDensity (Z : Finset ℂ) (w : ℂ → ℝ) :
    ContinuousOn (zeroDensity Z w) (Set.Ioi 0) :=
  continuousOn_finsetSum _ fun ρ _ => continuousOn_const.mul (continuousOn_real_cpow (ρ - 1))

private theorem critical_power {ρ : ℂ} (hρ : ρ.re = 1 / 2) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ ρ = (Real.sqrt x : ℂ) * phase ρ.im x := by
  have hrep : ρ = ((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I := by
    simpa only [hρ] using (Complex.re_add_im ρ).symm
  rw [phase, Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), ← hrep]

/-- Integrating the derivative of the low zero sum gives its endpoint difference. -/
theorem zeroPrefix_sub_eq_integral (Z : Finset ℂ) (w : ℂ → ℝ)
    (hcrit : ∀ ρ ∈ Z, ρ.re = 1 / 2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    zeroPrefix Z w b - zeroPrefix Z w a = ∫ x in a..b, zeroDensity Z w x := by
  have hint (ρ : ℂ) (_ : ρ ∈ Z) :
      IntervalIntegrable (fun x : ℝ => (w ρ : ℂ) * (x : ℂ) ^ (ρ - 1)) volume a b :=
    ((continuousOn_const.mul (continuousOn_real_cpow (ρ - 1))).mono
      (fun _ (hx : _ ∈ Set.Icc a b) => ha.trans_le hx.1)).intervalIntegrable_of_Icc hab
  unfold zeroPrefix zeroDensity
  rw [← sum_sub_distrib, intervalIntegral.integral_finsetSum hint]
  apply sum_congr rfl
  intro ρ hρ
  have h := hcrit ρ hρ
  have hr : (-1 : ℝ) < (ρ - 1).re := by rw [Complex.sub_re, Complex.one_re, h]; norm_num
  rw [intervalIntegral.integral_const_mul, integral_cpow (Or.inl hr), sub_add_cancel, sub_div, mul_sub]

private theorem zeroDensity_sq (Z : Finset ℂ) (w : ℂ → ℝ)
    (hcrit : ∀ ρ ∈ Z, ρ.re = 1 / 2) {x : ℝ} (hx : 0 < x) :
    ‖zeroDensity Z w x‖ ^ 2 = (1 / x) * ‖phaseSum Z w Complex.im (fun _ => 1) x‖ ^ 2 := by
  have he : zeroDensity Z w x = ((Real.sqrt x / x : ℝ) : ℂ) *
      phaseSum Z w Complex.im (fun _ => 1) x := by
    rw [zeroDensity, phaseSum, mul_sum]
    apply sum_congr rfl
    intro ρ hρ
    rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one,
      critical_power (hcrit ρ hρ) hx, Complex.ofReal_div, mul_one]
    ring
  have hscale : (Real.sqrt x / x) ^ 2 = 1 / x := by
    rw [div_pow, Real.sq_sqrt hx.le]
    field_simp
  rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), hscale]

private theorem zeroPrefix_sq (Z : Finset ℂ) (w : ℂ → ℝ)
    (hcrit : ∀ ρ ∈ Z, ρ.re = 1 / 2) {x : ℝ} (hx : 0 < x) :
    ‖zeroPrefix Z w x‖ ^ 2 = x * ‖phaseSum Z w Complex.im (fun ρ => ρ⁻¹) x‖ ^ 2 := by
  have he : zeroPrefix Z w x = (Real.sqrt x : ℂ) * phaseSum Z w Complex.im (fun ρ => ρ⁻¹) x := by
    rw [zeroPrefix, phaseSum, mul_sum]
    apply sum_congr rfl
    intro ρ hρ
    rw [critical_power (hcrit ρ hρ) hx, div_eq_mul_inv]
    ring
  rw [he, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx.le]

theorem zeroDensity_energy (Z : Finset ℂ) (w : ℂ → ℝ) (hw : ∀ ρ ∈ Z, 0 ≤ w ρ)
    (hcrit : ∀ ρ ∈ Z, ρ.re = 1 / 2) {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hrow : ∀ ρ ∈ Z, ∑ ρ' ∈ Z, w ρ' / (1 + |ρ.im - ρ'.im|) ≤ R) :
    (∫ x in a..b, ‖zeroDensity Z w x‖ ^ 2) ≤ (4 * b / a) * R * ∑ ρ ∈ Z, w ρ := by
  let F := phaseSum Z w Complex.im (fun _ => 1)
  have hF : ContinuousOn (fun x => ‖F x‖ ^ 2) (Set.Icc a b) :=
    ((continuousOn_phaseSum Z w Complex.im (fun _ => 1)).norm.pow 2).mono fun _ hx => ha.trans_le hx.1
  have hD : ContinuousOn (fun x => ‖zeroDensity Z w x‖ ^ 2) (Set.Icc a b) :=
    ((continuousOn_zeroDensity Z w).norm.pow 2).mono fun _ hx => ha.trans_le hx.1
  have hgram := phaseSum_sq_integral Z w Complex.im (fun _ => 1) hw ha hab hrow
  simp only [norm_one, one_pow, mul_one] at hgram
  calc
    _ ≤ ∫ x in a..b, (1 / a) * ‖F x‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hab (hD.intervalIntegrable_of_Icc hab)
        ((continuousOn_const.mul hF).intervalIntegrable_of_Icc hab)
      intro x hx
      rw [zeroDensity_sq Z w hcrit (ha.trans_le hx.1)]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ha hx.1) (sq_nonneg ‖F x‖)
    _ ≤ (1 / a) * ((4 * b) * R * ∑ ρ ∈ Z, w ρ) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hgram (by positivity)
    _ = _ := by ring

theorem zeroPrefix_energy (Z : Finset ℂ) (w : ℂ → ℝ) (hw : ∀ ρ ∈ Z, 0 ≤ w ρ)
    (hcrit : ∀ ρ ∈ Z, ρ.re = 1 / 2) {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hrow : ∀ ρ ∈ Z, ∑ ρ' ∈ Z, w ρ' / (1 + |ρ.im - ρ'.im|) ≤ R) :
    (∫ x in a..b, ‖zeroPrefix Z w x‖ ^ 2) ≤ (4 * b ^ 2) * R * ∑ ρ ∈ Z, w ρ / ‖ρ‖ ^ 2 := by
  let F := phaseSum Z w Complex.im (fun ρ => ρ⁻¹)
  have hF : ContinuousOn (fun x => ‖F x‖ ^ 2) (Set.Icc a b) :=
    ((continuousOn_phaseSum Z w Complex.im (fun ρ => ρ⁻¹)).norm.pow 2).mono fun _ hx => ha.trans_le hx.1
  have hP : ContinuousOn (fun x => ‖zeroPrefix Z w x‖ ^ 2) (Set.Icc a b) :=
    ((continuousOn_zeroPrefix Z w).norm.pow 2).mono fun _ hx => ha.trans_le hx.1
  have hgram := phaseSum_sq_integral Z w Complex.im (fun ρ => ρ⁻¹) hw ha hab hrow
  simp only [norm_inv, inv_pow, ← div_eq_mul_inv] at hgram
  calc
    _ ≤ ∫ x in a..b, b * ‖F x‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hab (hP.intervalIntegrable_of_Icc hab)
        ((continuousOn_const.mul hF).intervalIntegrable_of_Icc hab)
      intro x hx
      rw [zeroPrefix_sq Z w hcrit (ha.trans_le hx.1)]
      exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg ‖F x‖)
    _ ≤ b * ((4 * b) * R * ∑ ρ ∈ Z, w ρ / ‖ρ‖ ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hgram (ha.trans_le hab).le
    _ = _ := by ring

end

end Goldbach.MovingWindow
