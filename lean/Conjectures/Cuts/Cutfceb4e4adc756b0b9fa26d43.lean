import Mathlib.Data.Nat.Prime.Basic

-- child 1 zh: 小范围：对每个不超过 20 的 X，结论的其余条件成立。
-- child 1 en: Small range: for every X at most 20, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 20 的 X，结论的其余条件成立。
-- child 2 en: Large range: for every X above 20, the remaining conditions hold.

theorem Conjectures.Cuts.Cutfceb4e4adc756b0b9fa26d43
    (h₁ : ∀ (X : ℕ), X ≤ (20 : ℕ) → ∃ x n p : ℕ, X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000)
    (h₂ : ∀ (X : ℕ), (20 : ℕ) < X → ∃ x n p : ℕ, X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000) :
    (∀ X : ℕ, ∃ x n p : ℕ, X < x ∧ x ≤ n ∧ n ≤ 2 * x ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ x ^ 13231 < p ^ 10000) := by
  intro X
  by_cases hB : X ≤ (20 : ℕ)
  · exact h₁ X hB
  · exact h₂ X (by omega)
