import Mathlib

theorem Conjectures.Cuts.Task8b6eca3a57c3355bd56e6128 :
(
∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → (10 : ℕ) ^ (12 : ℕ) < ⌈x1⌉₊ ∧ ⌈x1⌉₊ ≤ (10 : ℕ) ^ (15 : ℕ) ∧ Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤ Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊
) := by
  intro x1 hx hx12
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.lt_ceil.mpr (by exact_mod_cast hx)
  · exact Nat.ceil_le.mpr (by exact_mod_cast hx12)
  · have h10 : (1 : ℝ) < (10 : ℝ) ^ (12 : ℕ) := by norm_num
    have hx1 : 1 < x1 := lt_trans h10 hx
    have hx0 : 0 < x1 := zero_lt_one.trans hx1
    have hlog : Real.log x1 ≤ Real.log ↑⌈x1⌉₊ := Real.log_le_log hx0 (Nat.le_ceil x1)
    have hpos : 0 < Real.log x1 := Real.log_pos hx1
    have hlog2 : Real.log (Real.log x1) ≤ Real.log (Real.log ↑⌈x1⌉₊) :=
      Real.log_le_log hpos hlog
    have hdiv : 2964e-9 / Real.log ↑⌈x1⌉₊ ≤ 2964e-9 / Real.log x1 :=
      div_le_div_of_nonneg_left (by norm_num) hpos hlog
    linarith
