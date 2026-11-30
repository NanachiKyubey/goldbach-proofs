import Mathlib

-- child 1 zh: 存在起点，使不超过十的十二次方的有界区间满足结论。
-- child 1 en: Some threshold gives the conclusion on the bounded range up to ten to the twelfth power.
-- child 2 zh: 超过十的十二次方的所有数满足相同结论。
-- child 2 en: Every number beyond ten to the twelfth power satisfies the same conclusion.
theorem Conjectures.Cuts.Cutcf45974202a7793a6b4e0fc0
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) → x2 % (24 : ℕ) = (6 : ℕ) → ∃ (x5 : ℕ), (x5 = x2 - (2 : ℕ) ∨ x5 = x2 ∨ x5 = x2 + (2 : ℕ)) ∧ ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ x2 / (3 : ℕ) ≤ x6 ∧ x6 ≤ (2 : ℕ) * x2 / (3 : ℕ) ∧ x6 + x7 = x5)
    (h₂ : ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) < x2 → x2 % (24 : ℕ) = (6 : ℕ) → ∃ (x5 : ℕ), (x5 = x2 - (2 : ℕ) ∨ x5 = x2 ∨ x5 = x2 + (2 : ℕ)) ∧ ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ x2 / (3 : ℕ) ≤ x6 ∧ x6 ≤ (2 : ℕ) * x2 / (3 : ℕ) ∧ x6 + x7 = x5) : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (24 : ℕ) = (6 : ℕ) → ∃ (x5 : ℕ), (x5 = x2 - (2 : ℕ) ∨ x5 = x2 ∨ x5 = x2 + (2 : ℕ)) ∧ ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ x2 / (3 : ℕ) ≤ x6 ∧ x6 ≤ (2 : ℕ) * x2 / (3 : ℕ) ∧ x6 + x7 = x5) := by
  obtain ⟨x1, h₁⟩ := h₁
  refine ⟨x1, ?_⟩
  intro x2 hx hm
  by_cases hb : x2 ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact h₁ x2 hx hb hm
  · exact h₂ x2 (lt_of_not_ge hb) hm
