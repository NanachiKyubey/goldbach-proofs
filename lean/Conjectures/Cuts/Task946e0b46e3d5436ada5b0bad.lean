import Mathlib
import Conjectures.JoshiAbc.HeightBridge

/-!
Logarithm of a product bound: a positive real bounded by a positive multiple of an exponential
satisfies the corresponding logarithmic bound.

The logarithm is monotone on the positives, turns the product into a sum, and undoes the
exponential.
-/

theorem Conjectures.Cuts.Task946e0b46e3d5436ada5b0bad : (∀ (x1 x2 x3 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x2 → x1 ≤ x2 * Real.exp x3 → Real.log x1 ≤ Real.log x2 + x3) := by
  intro x1 x2 x3 hx1 hx2 h
  calc Real.log x1 ≤ Real.log (x2 * Real.exp x3) := Real.log_le_log hx1 h
    _ = Real.log x2 + Real.log (Real.exp x3) := Real.log_mul hx2.ne' (Real.exp_ne_zero x3)
    _ = Real.log x2 + x3 := by rw [Real.log_exp]
