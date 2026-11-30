import Mathlib

-- child 1 zh: 零界情形
-- child 1 en: zero-bound case
-- child 2 zh: 正界情形
-- child 2 en: positive-bound case

theorem Conjectures.Cuts.Cut1a273f57aaab7b5f3558d504
    (h₁ : ∀ B : ℕ, B = 0 → ∃ n p : ℕ,
      B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 2 < p ^ 1)
    (h₂ : ∀ B : ℕ, B ≠ 0 → ∃ n p : ℕ,
      B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 2 < p ^ 1) :
    (∀ B : ℕ, ∃ n p : ℕ,
      B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 2 < p ^ 1) := by
  intro B
  by_cases h : B = 0
  · exact h₁ B h
  · exact h₂ B h
