import Mathlib

theorem Conjectures.Cuts.Taskbf9c39c99fb9a9b9e49773c6 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → Real.log x1 ≤ (136 : ℝ) →
      (10 : ℕ) ^ (19 : ℕ) < ⌈x1⌉₊ ∧
      Real.log ↑⌈x1⌉₊ ≤ (137 : ℝ) ∧
      Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤
        Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊ := by
  intro x hx hlog
  have hx1 : (1 : ℝ) < x := lt_trans (by norm_num) hx
  have hxpos : (0 : ℝ) < x := lt_trans zero_lt_one hx1
  have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hceil_pos : (0 : ℝ) < (⌈x⌉₊ : ℝ) := lt_of_lt_of_le hxpos hle
  have hlo : (10 : ℕ) ^ (19 : ℕ) < ⌈x⌉₊ := by
    apply Nat.lt_ceil.mpr
    norm_num at hx ⊢
    exact hx
  have hhi : Real.log (⌈x⌉₊ : ℝ) ≤ (137 : ℝ) := by
    have hlt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
    have h2x : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
      linarith
    have hlog_ceil : Real.log (⌈x⌉₊ : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hceil_pos h2x
    rw [Real.log_mul (by norm_num) hxpos.ne'] at hlog_ceil
    linarith
  have hmono :
      Real.log (Real.log x) - 2964e-9 / Real.log x ≤
        Real.log (Real.log (⌈x⌉₊ : ℝ)) - 2964e-9 / Real.log (⌈x⌉₊ : ℝ) := by
    have hlog_pos : (0 : ℝ) < Real.log x := Real.log_pos hx1
    have hlog_le : Real.log x ≤ Real.log (⌈x⌉₊ : ℝ) := Real.log_le_log hxpos hle
    have hloglog : Real.log (Real.log x) ≤ Real.log (Real.log (⌈x⌉₊ : ℝ)) :=
      Real.log_le_log hlog_pos hlog_le
    have hdiv : 2964e-9 / Real.log (⌈x⌉₊ : ℝ) ≤ 2964e-9 / Real.log x :=
      div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_le
    linarith
  exact ⟨hlo, hhi, hmono⟩
