import Mathlib
import Conjectures.Goldbach.MertensSmallRangeCert

/-!
Meissel-Mertens upper enclosure together with the real-to-ceiling monotonicity bridge.

Part one is the upper half of the certified enclosure of the Meissel-Mertens constant
proved in `Conjectures.Goldbach.MertensSmallRangeCert`.

Part two is elementary: for `1 < x ≤ y` both `log (log ·)` and `-2964e-9 / log ·` are
non-decreasing, so the main term `log (log t) - 2964e-9 / log t` is non-decreasing on
`(1, ∞)`.  The ceiling point satisfies `x ≤ ⌈x⌉₊`, which gives the bridge; the upper
restriction `x ≤ 10 ^ 8` is not needed.
-/

namespace Conjectures.Cuts.Task68e1f26148efbfab14490b00_aux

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

end Conjectures.Cuts.Task68e1f26148efbfab14490b00_aux

theorem Conjectures.Cuts.Task68e1f26148efbfab14490b00 :
    Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1) ≤ 0.261498 ∧ ∀ (x1 : ℝ), Real.exp (10 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → Real.log (Real.log x1) - 2964e-9 / Real.log x1 ≤ Real.log (Real.log ↑⌈x1⌉₊) - 2964e-9 / Real.log ↑⌈x1⌉₊ := by
  refine ⟨?_, ?_⟩
  · have h := Conjectures.Goldbach.MertensSmallRangeCert
    exact h.1.2
  · intro x1 hx1 _
    exact Conjectures.Cuts.Task68e1f26148efbfab14490b00_aux.main_term_mono
      (Conjectures.Cuts.Task68e1f26148efbfab14490b00_aux.one_lt_exp_ten.trans hx1)
      (Nat.le_ceil x1)
