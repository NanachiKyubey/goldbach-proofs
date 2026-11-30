import Mathlib

-- child 1 zh: 零界情形
-- child 1 en: zero-bound case
-- child 2 zh: 正界情形
-- child 2 en: positive-bound case

theorem Conjectures.Cuts.Cutf79a74a78875fa5257c457f5
    (h₁ : ∀ B : ℕ, B = 0 → ∃ n p : ℕ,
      B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 1323 < p ^ 1000)
    (h₂ : ∀ B : ℕ, B ≠ 0 → ∃ n p : ℕ,
      B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 1323 < p ^ 1000) :
    (∀ B : ℕ, ∃ n p : ℕ,
      B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 1323 < p ^ 1000) := by
  intro B
  by_cases h : B = 0
  · exact h₁ B h
  · exact h₂ B h
