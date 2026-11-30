import Mathlib

theorem Conjectures.Cuts.Taska2a3996146c0b326af14abb0 : (∀ x1 ≤ (0 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx1 hx2 hx3
  linarith
