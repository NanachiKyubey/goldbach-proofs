import Mathlib
import Conjectures.JoshiAbc.HeightBridge

namespace Conjectures.Cuts

/-- Exponentiating a logarithmic power bound: for `0 < x1`, `1 ≤ x2` and any real `x3`,
`log x1 ≤ x3 * log x2` implies `x1 ≤ x2 ^ x3`.  The base condition `1 ≤ x2` gives
`0 < x2`, so `x2 ^ x3 = exp (x3 * log x2)`, and `exp` is monotone. -/
theorem Task787189bfe68533f72606b3df :
    ∀ (x1 x2 x3 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) ≤ x2 → Real.log x1 ≤ x3 * Real.log x2 → x1 ≤ x2 ^ x3 := by
  intro x1 x2 x3 hx1 hx2 h
  have hx2pos : (0 : ℝ) < x2 := lt_of_lt_of_le zero_lt_one hx2
  calc x1 = Real.exp (Real.log x1) := (Real.exp_log hx1).symm
    _ ≤ Real.exp (x3 * Real.log x2) := Real.exp_le_exp.mpr h
    _ = Real.exp (Real.log x2 * x3) := by rw [mul_comm]
    _ = x2 ^ x3 := (Real.rpow_def_of_pos hx2pos x3).symm

end Conjectures.Cuts
