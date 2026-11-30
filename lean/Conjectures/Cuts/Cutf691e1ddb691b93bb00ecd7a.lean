import Mathlib

theorem Conjectures.Cuts.Cutf691e1ddb691b93bb00ecd7a
    (h₁ : ∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) → x1 ≤ (200000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1)
    (h₂ : ∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) → (200000000000 : ℕ) ≤ x1 → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) :
    ∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1 := by
  intro x1 h1 h2
  rcases le_total x1 200000000000 with h | h
  · exact h₁ x1 h1 h2 h
  · exact h₂ x1 h1 h2 h
