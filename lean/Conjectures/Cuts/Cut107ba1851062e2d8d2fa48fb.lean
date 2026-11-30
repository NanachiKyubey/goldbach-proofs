import Mathlib

-- child 1 zh: 在 [10^12, 10^14] 上，psi(x) - x 的单侧上界 0.94 sqrt(x) 成立。
-- child 1 en: On [10^12, 10^14] the one-sided bound psi x - x <= 0.94 sqrt x holds.
-- child 2 zh: 在 [10^14, 10^15] 上，同一单侧上界成立。
-- child 2 en: On [10^14, 10^15] the same one-sided bound holds.

theorem Conjectures.Cuts.Cut107ba1851062e2d8d2fa48fb
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h12 h15
  by_cases h : x1 ≤ (10 : ℝ) ^ (14 : ℕ)
  · exact h₁ x1 h12 h
  · exact h₂ x1 (le_of_lt (lt_of_not_ge h)) h15
