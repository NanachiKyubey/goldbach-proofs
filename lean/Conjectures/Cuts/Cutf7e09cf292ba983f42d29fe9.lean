import Mathlib

-- child 1 zh: 零界情形
-- child 1 en: zero-bound case
-- child 2 zh: 正界情形
-- child 2 en: positive-bound case

theorem Conjectures.Cuts.Cutf7e09cf292ba983f42d29fe9
    (h₁ : ∀ X : ℕ, X = 0 → ∃ x n p : ℕ,
      X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000)
    (h₂ : ∀ X : ℕ, X ≠ 0 → ∃ x n p : ℕ,
      X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000) :
    (∀ X : ℕ, ∃ x n p : ℕ,
      X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000) := by
  intro X
  by_cases h : X = 0
  · exact h₁ X h
  · exact h₂ X h
