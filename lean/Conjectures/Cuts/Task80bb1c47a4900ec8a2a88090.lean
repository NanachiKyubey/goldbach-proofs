import Mathlib

theorem Conjectures.Cuts.Task80bb1c47a4900ec8a2a88090 : (∀ (x1 x2 : ℝ), (22026 : ℝ) ≤ x1 → x1 ≤ x2 → Real.log (Real.log x1) + (2 : ℝ) / (√x1 * Real.log x1) ≤ Real.log (Real.log x2) + (2 : ℝ) / (√x2 * Real.log x2)) := by
  intro s t hs hst
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  -- log s > 9
  have he9 : Real.exp 9 < 22026 := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h2 : Real.exp 9 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : Real.exp 1 ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    have h4 : (2.7182818286 : ℝ) ^ 9 < 22026 := by norm_num
    linarith
  have hLs : 9 < Real.log s := by
    rw [Real.lt_log_iff_exp_lt hs0]; linarith
  have hLst : Real.log s ≤ Real.log t := Real.log_le_log hs0 hst
  set Ls := Real.log s with hLsdef
  set Lt := Real.log t with hLtdef
  have hLs0 : 0 < Ls := by linarith
  have hLt0 : 0 < Lt := by linarith
  set y := Lt - Ls with hy
  have hy0 : 0 ≤ y := by linarith
  -- square roots
  set a := √s with ha
  set b := √t with hb
  have ha148 : 148 ≤ a := by
    rw [ha, Real.le_sqrt (by norm_num) hs0.le]; nlinarith
  have hab : a ≤ b := Real.sqrt_le_sqrt hst
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  -- a / b ≥ 1 - y / 2
  have hr : 1 - y / 2 ≤ a / b := by
    have hdiv : a / b = √(s / t) := by rw [ha, hb, Real.sqrt_div' s ht0.le]
    have hlog : Real.log (s / t) = -y := by
      rw [Real.log_div hs0.ne' ht0.ne', hy]; ring
    have hexp : √(s / t) = Real.exp (-y / 2) := by
      have hpos : 0 < √(s / t) := Real.sqrt_pos.mpr (div_pos hs0 ht0)
      rw [← Real.exp_log hpos, Real.log_sqrt (div_pos hs0 ht0).le, hlog]
    rw [hdiv, hexp]
    have := Real.add_one_le_exp (-y / 2)
    linarith
  -- (1) log Lt - log Ls ≥ y / Lt
  have h1 : y / Lt ≤ Real.log Lt - Real.log Ls := by
    have hq : 0 < Lt / Ls := div_pos hLt0 hLs0
    have := Real.one_sub_inv_le_log_of_pos hq
    rw [Real.log_div hLt0.ne' hLs0.ne', inv_div] at this
    have e : 1 - Ls / Lt = y / Lt := by
      rw [hy]; field_simp
    linarith
  -- (2) the bracket is at most y / Lt
  have h2 : 2 / (a * Ls) - 2 / (b * Lt) ≤ y / Lt := by
    have key : (2 / (a * Ls) - 2 / (b * Lt)) * Lt = (2 / a) * (1 - a / b + y / Ls) := by
      rw [hy]; field_simp; ring
    have hbound : (2 / a) * (1 - a / b + y / Ls) ≤ y := by
      have hya : y / Ls ≤ y / 9 := div_le_div_of_nonneg_left hy0 (by norm_num) hLs.le
      have h2a : 2 / a ≤ 2 / 148 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha148
      have hin : 1 - a / b + y / Ls ≤ y / 2 + y / 9 := by linarith
      have hin0 : 0 ≤ 1 - a / b + y / Ls := by
        have : a / b ≤ 1 := (div_le_one hb0).mpr hab
        have : 0 ≤ y / Ls := div_nonneg hy0 hLs0.le
        linarith
      calc (2 / a) * (1 - a / b + y / Ls) ≤ (2 / 148) * (y / 2 + y / 9) := by
            apply mul_le_mul h2a hin hin0 (by norm_num)
        _ ≤ y := by nlinarith
    have : (2 / (a * Ls) - 2 / (b * Lt)) * Lt ≤ y := by rw [key]; exact hbound
    rw [le_div_iff₀ hLt0]
    exact this
  linarith
