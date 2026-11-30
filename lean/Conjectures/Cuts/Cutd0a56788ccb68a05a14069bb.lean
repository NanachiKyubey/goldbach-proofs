import Mathlib.Data.Nat.Prime.Basic

-- child 1 zh: 小范围：对每个不超过 20 的 B，结论的其余条件成立。
-- child 1 en: Small range: for every B at most 20, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 20 的 B，结论的其余条件成立。
-- child 2 en: Large range: for every B above 20, the remaining conditions hold.

theorem Conjectures.Cuts.Cutd0a56788ccb68a05a14069bb
    (h₁ : ∀ (B : ℕ), B ≤ (20 : ℕ) → ∃ p q : ℕ, B < p ∧ p < q ∧ q ≤ p + 4 ∧ p.Prime ∧ q.Prime)
    (h₂ : ∀ (B : ℕ), (20 : ℕ) < B → ∃ p q : ℕ, B < p ∧ p < q ∧ q ≤ p + 4 ∧ p.Prime ∧ q.Prime) :
    (∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p < q ∧ q ≤ p + 4 ∧ p.Prime ∧ q.Prime) := by
  intro B
  by_cases hB : B ≤ (20 : ℕ)
  · exact h₁ B hB
  · exact h₂ B (by omega)
