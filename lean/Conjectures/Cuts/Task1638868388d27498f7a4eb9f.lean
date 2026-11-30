import Mathlib

/-!
Premise 2/2 of the cut L-goldbach-cut-06b70cb961b56615eafad36b.

For `x1 > 0` and `x2 : ℕ` we compare `x1 / 2 * x2 / 2` with `x1 * x2 / 2`.
The left-hand side is `x1 * x2 / 4`, the right-hand side `x1 * x2 / 2`, and
`x1 * x2 ≥ 0` because `0 ≤ (x2 : ℝ)`. So the bound is `nlinarith` after
splitting the divisions by the nonzero constants.
-/

theorem Conjectures.Cuts.Task1638868388d27498f7a4eb9f :
    ∀ (x1 : ℝ) (x2 : ℕ), (0 : ℝ) < x1 → x1 / (2 : ℝ) * ↑x2 / (2 : ℝ) ≤ x1 * ↑x2 / (2 : ℝ) := by
  intro x1 x2 hx1
  have hx2 : (0 : ℝ) ≤ (x2 : ℝ) := Nat.cast_nonneg x2
  have hpos : (0 : ℝ) ≤ x1 * (x2 : ℝ) := mul_nonneg hx1.le hx2
  linarith
