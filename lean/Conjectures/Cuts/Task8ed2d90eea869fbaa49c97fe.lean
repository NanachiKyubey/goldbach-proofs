import Mathlib

theorem Conjectures.Cuts.Task8ed2d90eea869fbaa49c97fe :
    ∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14)}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) ^ ((1 : ℝ) - x4) := by
  intro x1 h1 h2
  exact absurd h2 (not_lt_of_ge h1)
