import Mathlib

-- child 1 zh: 有界区间内的剩余条件。
-- child 1 en: The residual condition on the bounded segment.
-- child 2 zh: 中间有界段。
-- child 2 en: The middle bounded segment.
-- child 3 zh: 大范围段。
-- child 3 en: The large range segment.

theorem Conjectures.Cuts.Cut26b14060af446bfd5dd6b9f9
    (h₁ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000000000 : ℕ) < x2 → x2 ≤ (1000000000000 : ℕ) → Even x2 → (∃ (x6 : ℕ), x2 = (4 : ℕ) * x6 + (2 : ℕ)) → ∃ (x7 : ℕ) (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x7 ∧ ((2 : ℕ) ^ x7) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ x2 = x8 + x9 + (2 : ℕ) ^ x7 ∧ x8 + x9 ≤ (3 : ℕ) * x8 ∧ (3 : ℕ) * x8 ≤ (2 : ℕ) * (x8 + x9))
    (h₂ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000000000 : ℕ) < x2 → (1000000000000 : ℕ) < x2 → x2 ≤ (1000000000000000 : ℕ) → Even x2 → (∃ (x6 : ℕ), x2 = (4 : ℕ) * x6 + (2 : ℕ)) → ∃ (x7 : ℕ) (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x7 ∧ ((2 : ℕ) ^ x7) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ x2 = x8 + x9 + (2 : ℕ) ^ x7 ∧ x8 + x9 ≤ (3 : ℕ) * x8 ∧ (3 : ℕ) * x8 ≤ (2 : ℕ) * (x8 + x9))
    (h₃ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000000000 : ℕ) < x2 → (1000000000000000 : ℕ) < x2 → Even x2 → (∃ (x6 : ℕ), x2 = (4 : ℕ) * x6 + (2 : ℕ)) → ∃ (x7 : ℕ) (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x7 ∧ ((2 : ℕ) ^ x7) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ x2 = x8 + x9 + (2 : ℕ) ^ x7 ∧ x8 + x9 ≤ (3 : ℕ) * x8 ∧ (3 : ℕ) * x8 ≤ (2 : ℕ) * (x8 + x9)) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, (1000000000 : ℕ) < x2 → Even x2 → (∃ (x6 : ℕ), x2 = (4 : ℕ) * x6 + (2 : ℕ)) → ∃ (x7 : ℕ) (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x7 ∧ ((2 : ℕ) ^ x7) ^ (2 : ℕ) ≤ x2 ∧ Nat.Prime x8 ∧ Nat.Prime x9 ∧ x2 = x8 + x9 + (2 : ℕ) ^ x7 ∧ x8 + x9 ≤ (3 : ℕ) * x8 ∧ (3 : ℕ) * x8 ≤ (2 : ℕ) * (x8 + x9)) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  refine ⟨a + b + c, ?_⟩
  intro x2 hx h9 hEven hmod
  by_cases h1 : x2 ≤ (1000000000000 : ℕ)
  · exact ha x2 (by omega) h9 h1 hEven hmod
  · by_cases h2 : x2 ≤ (1000000000000000 : ℕ)
    · exact hb x2 (by omega) h9 (Nat.lt_of_not_ge h1) h2 hEven hmod
    · exact hc x2 (by omega) h9 (Nat.lt_of_not_ge h2) hEven hmod
