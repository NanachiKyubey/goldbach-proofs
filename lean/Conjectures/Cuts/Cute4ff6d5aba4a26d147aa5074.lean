import Mathlib

-- premise 1 zh：小范围情形，起点不超过 10^6
-- premise 1 en: the small range, starting points up to 10^6
-- premise 2 zh：大范围情形，起点超过 10^6
-- premise 2 en: the large range, starting points beyond 10^6
theorem Conjectures.Cuts.Cute4ff6d5aba4a26d147aa5074
    (h1 : ∀ (x1 : ℕ), x1 ≠ (0 : ℕ) → x1 ≤ (10 : ℕ) ^ (6 : ℕ) →
      ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (331 : ℕ) < x4 ^ (250 : ℕ))
    (h2 : ∀ (x1 : ℕ), (10 : ℕ) ^ (6 : ℕ) < x1 →
      ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (331 : ℕ) < x4 ^ (250 : ℕ))
    : (∀ (x1 : ℕ), x1 ≠ (0 : ℕ) → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (331 : ℕ) < x4 ^ (250 : ℕ)) := by
  intro x1 hx
  by_cases hsmall : x1 ≤ (10 : ℕ) ^ (6 : ℕ)
  · exact h1 x1 hx hsmall
  · exact h2 x1 (Nat.lt_of_not_le hsmall)
