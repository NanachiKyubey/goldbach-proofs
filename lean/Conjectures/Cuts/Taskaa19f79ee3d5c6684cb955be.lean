import Mathlib

theorem Conjectures.Cuts.Taskaa19f79ee3d5c6684cb955be : (∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → x8 ^ (2 : ℕ) ≤ x7 → (2 : ℕ) * x8 ≤ x7 → ↑x7 ^ (7 / 120 : ℝ) * Real.log ↑x7 ^ x4 ≤ ↑x8 → ↑{x14 ∈ Finset.Icc (x7 - x8) x7 | (4 : ℕ) ≤ x14 ∧ Even x14 ∧ ∀ x15 ∈ Finset.range (x14 + (1 : ℕ)), ¬(Nat.Prime x15 ∧ Nat.Prime (x14 - x15))}.card ≤ x5 * ↑x8 / Real.log ↑x7 ^ x1) := by
  intro x1 hle hpos
  linarith
