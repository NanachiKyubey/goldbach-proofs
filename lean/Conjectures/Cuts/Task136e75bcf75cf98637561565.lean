import Mathlib

/-!
Real-to-ceiling bridge on the window `(exp 10, 10^12]`, adapted from
`Conjectures.Cuts.Task01d96ae778477a17079c7344` and `Conjectures.Cuts.Task68e1f26148efbfab14490b00`.

The main term `log (log t) - 2964e-9 / log t` is non-decreasing for `t > 1` by an entirely
elementary argument (no derivatives): `log` is monotone, so `log (log t)` is monotone on
`(1, ∞)` where `log t > 0`, and `c / log t` is antitone there because `c = 2964e-9 > 0`.
Since `x1 ≤ ⌈x1⌉₊` and `x1 > exp 10 > 1`, the value at `x1` is at most the value at `⌈x1⌉₊`.
The ceiling point stays in the window: `exp 10 < x1 ≤ ⌈x1⌉₊`, and `⌈x1⌉₊ ≤ 10^12` because
`x1 ≤ 10^12 = ((10 : ℕ) ^ 12 : ℝ)`.
-/

namespace Conjectures.Cuts.Task136e75bcf75cf98637561565_aux

theorem main_term_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    Real.log (Real.log x) - 2964e-9 / Real.log x ≤
      Real.log (Real.log y) - 2964e-9 / Real.log y := by
  have hy : 1 < y := hx.trans_le hxy
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hle : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  have hloglog : Real.log (Real.log x) ≤ Real.log (Real.log y) := Real.log_le_log hlogx hle
  have hrecip : 2964e-9 / Real.log y ≤ 2964e-9 / Real.log x := by
    have hinv := one_div_le_one_div_of_le hlogx hle
    have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2964e-9)
    simpa only [mul_one_div] using hmul
  linarith

theorem one_lt_exp_ten : (1 : ℝ) < Real.exp (10 : ℝ) := by
  calc (1 : ℝ) = Real.exp (0 : ℝ) := Real.exp_zero.symm
    _ < Real.exp (10 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)

end Conjectures.Cuts.Task136e75bcf75cf98637561565_aux

theorem Conjectures.Cuts.Task136e75bcf75cf98637561565 :
    ∀ (x1 : ℝ), Real.exp (10 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      Real.exp (10 : ℝ) < ↑⌈x1⌉₊ ∧ ⌈x1⌉₊ ≤ (10 : ℕ) ^ (12 : ℕ) ∧
      Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤
        Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊ := by
  intro x1 hx1 hx2
  have h1 : 1 < x1 :=
    Conjectures.Cuts.Task136e75bcf75cf98637561565_aux.one_lt_exp_ten.trans hx1
  have hceil : x1 ≤ (⌈x1⌉₊ : ℝ) := Nat.le_ceil x1
  have hlow : Real.exp (10 : ℝ) < (⌈x1⌉₊ : ℝ) := lt_of_lt_of_le hx1 hceil
  have hupp : ⌈x1⌉₊ ≤ (10 : ℕ) ^ (12 : ℕ) := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hx2
  refine ⟨hlow, hupp, ?_⟩
  exact Conjectures.Cuts.Task136e75bcf75cf98637561565_aux.main_term_mono h1 hceil
