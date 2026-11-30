import Mathlib

/-!
Monotonicity of the double logarithm under rounding up (cut L-goldbach-cut-a67df6ae751d59f5d7b24672).

For `1 < x1`, `x1 ≤ ⌈x1⌉₊` and `log` is monotone on the positives, so
`log (log x1) ≤ log (log ⌈x1⌉₊)`; the inner logarithm is positive because `1 < x1`.
-/

theorem Conjectures.Cuts.Taska67df6ae751d59f5d7b24672 :
    ∀ (x1 : ℝ), (1 : ℝ) < x1 → Real.log (Real.log x1) ≤ Real.log (Real.log ↑⌈x1⌉₊) := by
  intro x1 hx
  have hxpos : (0 : ℝ) < x1 := by linarith
  have hceil : x1 ≤ (⌈x1⌉₊ : ℝ) := Nat.le_ceil x1
  have hlogpos : 0 < Real.log x1 := Real.log_pos hx
  have h1 : Real.log x1 ≤ Real.log (⌈x1⌉₊ : ℝ) := Real.log_le_log hxpos hceil
  exact Real.log_le_log hlogpos h1
