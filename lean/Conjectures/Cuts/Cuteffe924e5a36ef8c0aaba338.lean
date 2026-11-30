import Mathlib

-- child 1 zh: 边界值二十一情形
-- child 1 en: boundary case with bound twenty-one
-- child 2 zh: 其余大范围情形
-- child 2 en: remaining large-range cases

theorem Conjectures.Cuts.Cuteffe924e5a36ef8c0aaba338
    (h₁ : ∀ B : ℕ, 20 < B → B = 21 → ∃ n p : ℕ,
      B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 132301 < p ^ 100000)
    (h₂ : ∀ B : ℕ, 20 < B → B ≠ 21 → ∃ n p : ℕ,
      B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 132301 < p ^ 100000) :
    (∀ B : ℕ, 20 < B → ∃ n p : ℕ,
      B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 132301 < p ^ 100000) := by
  intro B hB
  by_cases h : B = 21
  · exact h₁ B hB h
  · exact h₂ B hB h
