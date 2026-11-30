import Mathlib

-- child 1 zh: 零指数层 x1 = 0 上，窗口例外计数界成立。
-- child 1 en: On the zero-exponent layer x1 = 0 the window counting bound holds.
-- child 2 zh: 正指数层 x1 ≠ 0 上，同一计数界成立。
-- child 2 en: On the positive-exponent layer x1 != 0 the same bound holds.
theorem Conjectures.Cuts.Cut7016d269716d7fbeb8c1f899
    (h₁ : ∀ (x1 : ℕ), x1 = (0 : ℕ) → ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Ioc (x3 / (2 : ℕ)) ((3 : ℕ) * x3 / (4 : ℕ)) | Even x5 ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧ x5 - x6 < x6 ∧ (x6 - (x5 - x6)) ^ (2 : ℕ) ≤ x5 ∧ (x6 - (x5 - x6) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x3 ^ x1 ≤ (1 / 2 : ℝ) * ↑x3)
    (h₂ : ∀ (x1 : ℕ), x1 ≠ (0 : ℕ) → ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Ioc (x3 / (2 : ℕ)) ((3 : ℕ) * x3 / (4 : ℕ)) | Even x5 ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧ x5 - x6 < x6 ∧ (x6 - (x5 - x6)) ^ (2 : ℕ) ≤ x5 ∧ (x6 - (x5 - x6) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x3 ^ x1 ≤ (1 / 2 : ℝ) * ↑x3)
    : (∀ (x1 : ℕ), ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → ↑{x5 ∈ Finset.Ioc (x3 / (2 : ℕ)) ((3 : ℕ) * x3 / (4 : ℕ)) | Even x5 ∧ ¬∃ x6 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x6 ∧ Nat.Prime (x5 - x6) ∧ x5 - x6 < x6 ∧ (x6 - (x5 - x6)) ^ (2 : ℕ) ≤ x5 ∧ (x6 - (x5 - x6) + (1 : ℕ)).primeFactorsList.length ≤ (3 : ℕ)}.card * Real.log ↑x3 ^ x1 ≤ (1 / 2 : ℝ) * ↑x3) := by
  intro x1
  by_cases hcut : x1 = 0
  · exact h₁ x1 hcut
  · exact h₂ x1 hcut
