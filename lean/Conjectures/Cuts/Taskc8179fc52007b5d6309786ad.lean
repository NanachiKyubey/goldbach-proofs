import Mathlib

theorem Conjectures.Cuts.Taskc8179fc52007b5d6309786ad :
    ∀ (x1 : ℝ) (x2 : ℕ) (x3 : ℝ), |x3| ≤ x1 * ↑x2 → -(x1 * ↑x2) ≤ x3 := by
  intro x1 x2 x3 h
  have h1 : -|x3| ≤ x3 := neg_abs_le x3
  have h2 : -(x1 * ↑x2) ≤ -|x3| := neg_le_neg h
  exact le_trans h2 h1
