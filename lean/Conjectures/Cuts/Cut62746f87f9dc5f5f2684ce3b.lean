import Mathlib.Data.Nat.Prime.Basic

-- child 1 zh: 小范围：对每个不超过 20 的 B，结论的其余条件成立。
-- child 1 en: Small range: for every B at most 20, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 20 的 B，结论的其余条件成立。
-- child 2 en: Large range: for every B above 20, the remaining conditions hold.

theorem Conjectures.Cuts.Cut62746f87f9dc5f5f2684ce3b
    (h₁ : ∀ (B : ℕ), B ≤ (20 : ℕ) → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+2).Prime)
    (h₂ : ∀ (B : ℕ), (20 : ℕ) < B → ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+2).Prime) :
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+2).Prime) := by
  intro B
  by_cases hB : B ≤ (20 : ℕ)
  · exact h₁ B hB
  · exact h₂ B (by omega)
