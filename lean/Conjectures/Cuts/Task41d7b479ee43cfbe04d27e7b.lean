import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

theorem Conjectures.Cuts.Task41d7b479ee43cfbe04d27e7b : (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (20 : ℕ) → Chebyshev.psi x1 - Chebyshev.theta x1 ≤ 1e-7 * x1) := by
  intro x hxlow hxhigh
  have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 10 ^ (19 : ℕ)).trans hxlow
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hlog10 : Real.log 10 ≤ 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num),
      Real.log_le_sub_one_of_pos (show 0 < (5 : ℝ) by norm_num)]
  have hlog : Real.log x ≤ 100 := by
    calc
      Real.log x ≤ Real.log ((10 : ℝ) ^ (20 : ℕ)) :=
        Real.log_le_log (zero_lt_one.trans_le hx1) hxhigh
      _ = 20 * Real.log 10 := by rw [Real.log_pow]; norm_num
      _ ≤ 100 := by linarith only [hlog10]
  have hsqrt : (2000000000 : ℝ) ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le ((by norm_num : (2000000000 : ℝ)^2 ≤ 10^(19:ℕ)).trans hxlow)
  calc
    _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.psi_sub_theta_le hx1
    _ ≤ 200 * Real.sqrt x := by
      nlinarith only [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)]
    _ ≤ 1e-7 * x := by
      nlinarith only [mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx0]
