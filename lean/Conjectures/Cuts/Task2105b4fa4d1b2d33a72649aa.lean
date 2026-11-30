import Mathlib

namespace Conjectures.Cuts.Task2105b4fa4d1b2d33a72649aa_aux

private lemma log_ten_pow_nine_lt : Real.log ((10 : ℝ) ^ (9 : ℕ)) < (3000 : ℝ) := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hlog : Real.log (10 : ℝ) ≤ 10 - 1 := Real.log_le_sub_one_of_pos h10
  have hpow : Real.log ((10 : ℝ) ^ (9 : ℕ)) = 9 * Real.log (10 : ℝ) := by
    rw [Real.log_pow]
    norm_num
  linarith

end Conjectures.Cuts.Task2105b4fa4d1b2d33a72649aa_aux

theorem Conjectures.Cuts.Task2105b4fa4d1b2d33a72649aa :
    ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) →
      |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1 := by
  intro x1 hx1 hlog hx
  have hpos : (0 : ℝ) < x1 := by linarith
  have hmono : Real.log x1 ≤ Real.log ((10 : ℝ) ^ (9 : ℕ)) :=
    Real.log_le_log hpos hx
  have hlt := Conjectures.Cuts.Task2105b4fa4d1b2d33a72649aa_aux.log_ten_pow_nine_lt
  linarith
