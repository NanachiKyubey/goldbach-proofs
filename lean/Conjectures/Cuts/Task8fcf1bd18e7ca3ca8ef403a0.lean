import Mathlib

theorem Conjectures.Cuts.Task8fcf1bd18e7ca3ca8ef403a0 : (∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∀ (x4 x5 : ℝ), (0 : ℝ) < x4 → (0 : ℝ) < x5 → ∃ (x8 : ℕ), ∀ (x9 x10 : ℕ), x8 ≤ x9 → x10 ≤ x9 → ↑x9 ^ (7 / 120 : ℝ) * Real.log ↑x9 ^ x4 ≤ ↑x10 → ↑{x14 ∈ Finset.Icc (x9 - x10) x9 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x5 * ↑x10 / Real.log ↑x9 ^ x1) := by
  intro x1 hx1 hx1pos
  linarith
