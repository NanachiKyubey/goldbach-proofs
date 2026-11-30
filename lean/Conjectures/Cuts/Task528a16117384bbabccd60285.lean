import Mathlib

/-- At the frozen threshold, the elementary Euler-factor allowance fits the budget. -/
theorem Conjectures.Cuts.Task528a16117384bbabccd60285 : ∀ x : ℝ, (10 : ℝ)^12 ≤ x →
    (105 : ℝ) * Real.log x ≤ x / (10080 * Real.log x) := by
  intro x hx
  have hx0 : 0 < x := by norm_num at hx; positivity
  have hx1 : 1 < x := by norm_num at hx; linarith
  let t := x ^ (1/6 : ℝ)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx0 _
  have ht6 : t^6 = x := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have ht : (100 : ℝ) ≤ t := by
    by_contra! hlt
    have h := pow_lt_pow_left₀ hlt ht0.le (by decide : (6:ℕ) ≠ 0)
    rw [ht6] at h
    norm_num at h hx
    linarith
  have hlog : Real.log x ≤ 6*t := by
    rw [← ht6, Real.log_pow]
    have h := Real.log_le_sub_one_of_pos ht0
    norm_num
    linarith
  have hlog0 : 0 < Real.log x := Real.log_pos hx1
  have ht4 : (100:ℝ)^4 ≤ t^4 := pow_le_pow_left₀ (by norm_num) ht _
  apply (le_div_iff₀ (by positivity : 0 < 10080 * Real.log x)).mpr
  calc
    _ = (105 * 10080 : ℝ) * Real.log x ^ 2 := by ring
    _ ≤ (105 * 10080 : ℝ) * (6*t)^2 := by gcongr
    _ = (38102400 : ℝ) * t^2 := by ring
    _ ≤ t^4 * t^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg t)
      norm_num at ht4
      linarith
    _ = x := by rw [← pow_add, ht6]
