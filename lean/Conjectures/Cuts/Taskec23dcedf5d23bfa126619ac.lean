import Mathlib

theorem Conjectures.Cuts.Taskec23dcedf5d23bfa126619ac :
(
∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Real.exp (100 : ℝ) < ↑⌈x1⌉₊ ∧ (3000 : ℝ) ≤ Real.log ↑⌈x1⌉₊ ∧ Real.log (3000 : ℝ) ≤ Real.log (Real.log ↑⌈x1⌉₊) ∧ Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤ Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊
) := by
  intro x2 hx hlo
  have hx1 : 1 < x2 := lt_trans (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)) hx
  have hx0 : 0 < x2 := zero_lt_one.trans hx1
  have hceil : Real.exp (100 : ℝ) < (↑⌈x2⌉₊ : ℝ) := lt_of_lt_of_le hx (Nat.le_ceil x2)
  have hlogle : Real.log x2 ≤ Real.log (↑⌈x2⌉₊ : ℝ) := Real.log_le_log hx0 (Nat.le_ceil x2)
  have hcert1 : (3000 : ℝ) ≤ Real.log (↑⌈x2⌉₊ : ℝ) := le_trans hlo hlogle
  have hcert2 : Real.log (3000 : ℝ) ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 3000) hcert1
  refine ⟨hceil, hcert1, hcert2, ?_⟩
  have hpos : 0 < Real.log x2 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3000) hlo
  have hlog2 : Real.log (Real.log x2) ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) :=
    Real.log_le_log hpos hlogle
  have hdiv : 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ) ≤ 2964e-9 / Real.log x2 :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2964e-9) hpos hlogle
  linarith
