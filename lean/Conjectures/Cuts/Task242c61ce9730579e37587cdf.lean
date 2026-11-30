import Mathlib

theorem Conjectures.Cuts.Task242c61ce9730579e37587cdf : (∀ x1 ≤ (9999999999 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx1 hx2 hx3
  linarith
