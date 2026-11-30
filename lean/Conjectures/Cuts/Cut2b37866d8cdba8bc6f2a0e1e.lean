import Mathlib.Data.Nat.Prime.Basic

-- child 1 zh: 小范围：对每个不超过 20 的 B，结论的其余条件成立。
-- child 1 en: Small range: for every B at most 20, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 20 的 B，结论的其余条件成立。
-- child 2 en: Large range: for every B above 20, the remaining conditions hold.

theorem Conjectures.Cuts.Cut2b37866d8cdba8bc6f2a0e1e
    (h₁ : ∀ (B : ℕ), B ≤ (20 : ℕ) → ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 331 < p ^ 250)
    (h₂ : ∀ (B : ℕ), (20 : ℕ) < B → ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 331 < p ^ 250) :
    (∀ B : ℕ, ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 331 < p ^ 250) := by
  intro B
  by_cases hB : B ≤ (20 : ℕ)
  · exact h₁ B hB
  · exact h₂ B (by omega)
