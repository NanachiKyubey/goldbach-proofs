import Mathlib

theorem Conjectures.Cuts.Taskef1154700879ac83432873b8 :
(
∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℕ) ^ (19 : ℕ) < ⌈x1⌉₊ ∧ (19 : ℝ) * Real.log (10 : ℝ) < Real.log ↑⌈x1⌉₊ ∧ Real.log ((19 : ℝ) * Real.log (10 : ℝ)) < Real.log (Real.log ↑⌈x1⌉₊) ∧ Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤ Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊
) := by
  intro x1 hx
  have hlo : (10 : ℕ) ^ (19 : ℕ) < ⌈x1⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hx)
  have hceil : (10 : ℝ) ^ (19 : ℕ) < (↑⌈x1⌉₊ : ℝ) := lt_of_lt_of_le hx (Nat.le_ceil x1)
  have hpow : (0 : ℝ) < (10 : ℝ) ^ (19 : ℕ) := by norm_num
  have hcert1 : (19 : ℝ) * Real.log (10 : ℝ) < Real.log (↑⌈x1⌉₊ : ℝ) := by
    have h := Real.log_lt_log hpow hceil
    simpa [Real.log_pow] using h
  have hpos19 : (0 : ℝ) < (19 : ℝ) * Real.log (10 : ℝ) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hcert2 : Real.log ((19 : ℝ) * Real.log (10 : ℝ)) < Real.log (Real.log (↑⌈x1⌉₊ : ℝ)) :=
    Real.log_lt_log hpos19 hcert1
  refine ⟨hlo, hcert1, hcert2, ?_⟩
  have h10 : (1 : ℝ) < (10 : ℝ) ^ (19 : ℕ) := by norm_num
  have hx1 : 1 < x1 := lt_trans h10 hx
  have hx0 : 0 < x1 := zero_lt_one.trans hx1
  have hlog : Real.log x1 ≤ Real.log ↑⌈x1⌉₊ := Real.log_le_log hx0 (Nat.le_ceil x1)
  have hpos : 0 < Real.log x1 := Real.log_pos hx1
  have hlog2 : Real.log (Real.log x1) ≤ Real.log (Real.log ↑⌈x1⌉₊) :=
    Real.log_le_log hpos hlog
  have hdiv : 2964e-9 / Real.log ↑⌈x1⌉₊ ≤ 2964e-9 / Real.log x1 :=
    div_le_div_of_nonneg_left (by norm_num) hpos hlog
  linarith
