import GBLinnikMajorParseval

open Finset GBLinnikCircle GBLinnikFourier GBLinnikWeights
namespace GBLinnikMajor

theorem wave_norm (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 := by
  unfold wave
  rw [Complex.norm_exp]
  have h : ((2 : ℂ) * ↑Real.pi * Complex.I * (k:ℂ) * (t:ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [h, Real.exp_zero]

theorem wave_nat_pow (k : ℕ) (t : ℝ) : wave (k:ℤ) t = wave 1 t ^ k := by
  induction k with
  | zero => simp [wave]
  | succ k ih => rw [pow_succ, ← ih, ← wave_add]; push_cast; rfl

theorem wave_diff_le (k : ℕ) (t : ℝ) : ‖wave (k:ℤ) t-1‖ ≤ k * ‖wave 1 t-1‖ := by
  rw [wave_nat_pow, ← geom_sum_mul, norm_mul]
  have h : ‖∑ i ∈ range k, wave 1 t ^ i‖ ≤ (k:ℝ) := by
    calc
      _ ≤ ∑ i ∈ range k, ‖wave 1 t ^ i‖ := norm_sum_le .. 
      _ = _ := by simp [norm_pow, wave_norm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem one_sub_re_wave_half (k : ℤ) (t : ℝ) :
    1 - (wave k t).re = ‖wave k t-1‖^2/2 := by
  let z := wave k t
  have hn : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq]; simp [z,wave_norm]
  have h := Complex.normSq_eq_norm_sq (z-1)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h hn
  change 1-z.re = ‖z-1‖^2/2
  rw [← h]
  nlinarith

noncomputable def moment1 (L : ℕ) : ℝ :=
  ∑ m : Fin L, weight L m*(2:ℝ)^(m.val+1)

noncomputable def moment2 (L : ℕ) : ℝ :=
  ∑ m : Fin L, weight L m*((2:ℝ)^(m.val+1))^2

theorem moment1_nonneg (L : ℕ) : 0 ≤ moment1 L :=
  sum_nonneg fun m _ => mul_nonneg (weight_nonneg ..) (by positivity)

theorem moment2_nonneg (L : ℕ) : 0 ≤ moment2 L :=
  sum_nonneg fun m _ => mul_nonneg (weight_nonneg ..) (by positivity)

theorem shift_linear_point {L : ℕ} (hL : 4 ≤ L) (t : ℝ) :
    1-(shiftSpectrum L t).re ≤ moment2 L*‖wave 1 t-1‖^2/2 := by
  have hEq : 1-(shiftSpectrum L t).re =
      ∑ m : Fin L, weight L m*(1-(wave ((2^((m:ℕ)+1):ℕ):ℤ) t).re) := by
    unfold shiftSpectrum GBLinnikCircle.spectrum
    change 1 - Complex.reCLM _ = _
    rw [map_sum]
    nth_rw 1 [← weight_sum_one L hL]
    simp only [mul_sub, mul_one, sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    change (↑(weight L i) * _ : ℂ).re = _
    simp [Complex.mul_re]
  rw [hEq]
  calc
    _ ≤ ∑ m : Fin L, weight L m * (((2:ℝ)^(m.val+1))*‖wave 1 t-1‖)^2/2 := by
      apply sum_le_sum
      intro m hm
      rw [one_sub_re_wave_half, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg ..)
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact_mod_cast wave_diff_le (2^(m.val+1)) t
    _ = _ := by
      unfold moment2
      simp only [sum_mul, sum_div]
      apply sum_congr rfl
      intro m hm
      ring

theorem shift_quadratic_point {L : ℕ} (hL : 4 ≤ L) (t : ℝ) :
    ‖1-shiftSpectrum L t‖^2 ≤ (moment1 L)^2*‖wave 1 t-1‖^2 := by
  have hEq : 1-shiftSpectrum L t =
      ∑ m : Fin L, (weight L m:ℂ)*(1-wave ((2^((m:ℕ)+1):ℕ):ℤ) t) := by
    unfold shiftSpectrum GBLinnikCircle.spectrum
    simp only [mul_sub, mul_one, sum_sub_distrib]
    congr 1
    rw [← Complex.ofReal_sum, weight_sum_one L hL, Complex.ofReal_one]
  have hb : ‖1-shiftSpectrum L t‖ ≤ moment1 L*‖wave 1 t-1‖ := by
    rw [hEq]
    calc
      _ ≤ ∑ m : Fin L, ‖(weight L m:ℂ)*(1-wave ((2^((m:ℕ)+1):ℕ):ℤ) t)‖ := norm_sum_le ..
      _ ≤ ∑ m : Fin L, weight L m * (((2:ℝ)^(m.val+1))*‖wave 1 t-1‖) := by
        apply sum_le_sum
        intro m hm
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg ..),norm_sub_rev]
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg ..)
        exact_mod_cast wave_diff_le (2^(m.val+1)) t
      _ = _ := by
        unfold moment1
        rw [sum_mul]
        simp only [mul_assoc]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2


end GBLinnikMajor
#print axioms GBLinnikMajor.wave_diff_le
#print axioms GBLinnikMajor.one_sub_re_wave_half
#print axioms GBLinnikMajor.shift_linear_point
#print axioms GBLinnikMajor.shift_quadratic_point
