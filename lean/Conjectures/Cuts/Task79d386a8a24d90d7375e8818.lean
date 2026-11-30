import Mathlib

theorem Conjectures.Cuts.Task79d386a8a24d90d7375e8818 : (∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with (3 : ℕ) * x8 ≤ (2 : ℕ) * x5 ∧ (2 : ℕ) * x5 ≤ (6 : ℕ) * x8, ∑ x9 ∈ Finset.range (3 : ℕ), (if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ)) * if Nat.Prime (x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) then Real.log ↑(x5 + (2 : ℕ) * x9 - (2 : ℕ) - x8) else (0 : ℝ)) + x1 * ↑x5) := by
  intro x1 h1 h2
  linarith
