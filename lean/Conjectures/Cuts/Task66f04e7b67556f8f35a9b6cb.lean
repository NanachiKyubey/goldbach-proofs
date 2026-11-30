import Mathlib

theorem Conjectures.Cuts.Task66f04e7b67556f8f35a9b6cb :
    ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9).Coprime (30 : ℕ) then (15 / 4 : ℝ) else (0 : ℝ)) ≤ ((2 : ℝ) * ∑ x9 ∈ Finset.range (x6 + (1 : ℕ)) with (3 : ℕ) * x9 ≤ (2 : ℕ) * x6 ∧ (2 : ℕ) * x6 ≤ (6 : ℕ) * x9, ∑ x10 ∈ Finset.range (3 : ℕ), (if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ)) * if Nat.Prime (x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) then Real.log ↑(x6 + (2 : ℕ) * x10 - (2 : ℕ) - x9) else (0 : ℝ)) + x1 * ↑x6 := by
  intro x1 h1 h2 h3
  linarith
