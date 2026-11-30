import Mathlib

-- child 1 zh: 下段：10^10 ≤ x1 ≤ 10^15 上的同一单向 Chebyshev psi 下界。
-- child 1 en: Lower segment: the same one-sided Chebyshev psi lower bound for 10^10 <= x1 <= 10^15.
-- child 2 zh: 上段：10^15 < x1 ≤ (10^10+10^19)/2 上的同一单向 psi 下界。
-- child 2 en: Upper segment: the same one-sided psi lower bound for 10^15 < x1 <= (10^10+10^19)/2.

theorem Conjectures.Cuts.Cut40dbfd93fa3ee66183d369a3
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) → (10 : ℝ) ^ (15 : ℕ) < x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h10 hHalf
  by_cases h : x1 ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h₁ x1 h10 hHalf h
  · exact h₂ x1 h10 hHalf (lt_of_not_ge h)
