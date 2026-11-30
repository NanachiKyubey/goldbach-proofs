import Mathlib

theorem Conjectures.Cuts.Taskb2cb528142c0f988aaa5830d : (∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ (0 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  -- The hypothesis already gives psi x - x <= 0, and 0.94 * sqrt x is nonnegative.
  intro x _ _ h
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  linarith
