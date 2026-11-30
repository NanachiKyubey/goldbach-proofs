import Mathlib

/-!
Exponentiation of a logarithmic bound: a positive real whose logarithm is bounded by a constant
plus a multiple of another logarithm satisfies the corresponding multiplicative bound.

Exponentiate both sides, split the exponential of the sum, undo the logarithms, and fold the
remaining exponential into a real power.
-/

theorem Conjectures.Cuts.Taska0b45905189cb64da0859cfe : (∀ (x1 x2 x3 x4 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x2 → (0 : ℝ) < x4 → Real.log x1 ≤ Real.log x2 + x3 * Real.log x4 → x1 ≤ x2 * x4 ^ x3) := by
  intro x1 x2 x3 x4 hx1 hx2 hx4 h
  have hexp : Real.exp (Real.log x1) ≤ Real.exp (Real.log x2 + x3 * Real.log x4) :=
    Real.exp_le_exp.mpr h
  rw [Real.exp_log hx1, Real.exp_add, Real.exp_log hx2] at hexp
  have hrpow : x4 ^ x3 = Real.exp (Real.log x4 * x3) := Real.rpow_def_of_pos hx4 x3
  rw [hrpow, mul_comm (Real.log x4) x3]
  exact hexp
