import Mathlib

theorem Conjectures.Cuts.Taskccbf3beaab06a62d379a13b3 : (∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 ∈ Finset.Ioc x5 (x5 + x5 / (2 : ℕ)) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x1 * √↑x5) := by
  intro x1 h1 h2
  linarith
