import Mathlib

theorem Conjectures.Cuts.Taska7ba4f6e0674ca12367e6c03 : (∀ x1 ≤ (99999999999999 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx1 hx2 hx3
  linarith
