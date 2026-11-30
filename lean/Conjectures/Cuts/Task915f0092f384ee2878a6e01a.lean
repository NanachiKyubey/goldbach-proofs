import Mathlib

theorem Conjectures.Cuts.Task915f0092f384ee2878a6e01a :
(
∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log x1 ≤ (1500 : ℝ) → Real.exp (100 : ℝ) < ↑⌈x1⌉₊ ∧ ⌈x1⌉₊ ≤ ⌈Real.exp (1500 : ℝ)⌉₊ ∧ (100 : ℝ) < Real.log ↑⌈x1⌉₊ ∧ Real.log (100 : ℝ) < Real.log (Real.log ↑⌈x1⌉₊) ∧ Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤ Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊
) := by
  intro x2 hx hlog
  have hx1 : 1 < x2 := lt_trans (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 100)) hx
  have hx0 : 0 < x2 := zero_lt_one.trans hx1
  have hceil : Real.exp (100 : ℝ) < (↑⌈x2⌉₊ : ℝ) := lt_of_lt_of_le hx (Nat.le_ceil x2)
  have hbound : ⌈x2⌉₊ ≤ ⌈Real.exp (1500 : ℝ)⌉₊ := by
    have hle : x2 ≤ Real.exp (1500 : ℝ) := (Real.log_le_iff_le_exp hx0).mp hlog
    exact Nat.ceil_mono hle
  have hcert1 : (100 : ℝ) < Real.log (↑⌈x2⌉₊ : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hceil
    simpa [Real.log_exp] using h
  have hcert2 : Real.log (100 : ℝ) < Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) :=
    Real.log_lt_log (by norm_num : (0 : ℝ) < 100) hcert1
  refine ⟨hceil, hbound, hcert1, hcert2, ?_⟩
  have hlogle : Real.log x2 ≤ Real.log (↑⌈x2⌉₊ : ℝ) := Real.log_le_log hx0 (Nat.le_ceil x2)
  have hpos : 0 < Real.log x2 := Real.log_pos hx1
  have hlog2 : Real.log (Real.log x2) ≤ Real.log (Real.log (↑⌈x2⌉₊ : ℝ)) :=
    Real.log_le_log hpos hlogle
  have hdiv : 2964e-9 / Real.log (↑⌈x2⌉₊ : ℝ) ≤ 2964e-9 / Real.log x2 :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2964e-9) hpos hlogle
  linarith
