import Mathlib

-- child 1 zh: 边界值二十一情形
-- child 1 en: boundary case with bound twenty-one
-- child 2 zh: 其余大范围情形
-- child 2 en: remaining large-range cases

theorem Conjectures.Cuts.Cut7dfbcd993b0b29661e6b9472
    (h₁ : ∀ X : ℕ, 20 < X → X = 21 → ∃ x n p : ℕ,
      X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000)
    (h₂ : ∀ X : ℕ, 20 < X → X ≠ 21 → ∃ x n p : ℕ,
      X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000) :
    (∀ X : ℕ, 20 < X → ∃ x n p : ℕ,
      X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000) := by
  intro X hX
  by_cases h : X = 21
  · exact h₁ X hX h
  · exact h₂ X hX h
