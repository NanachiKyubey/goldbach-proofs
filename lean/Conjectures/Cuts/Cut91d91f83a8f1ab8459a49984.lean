import Mathlib

-- child 1 zh: [10^10, 10^12] 上 ψ 的单侧误差不超过 0.94√x。
-- child 1 en: On [10^10, 10^12] the one-sided psi error stays at most 0.94 sqrt(x).
-- child 2 zh: [10^12, 10^15] 上同一单侧误差界成立。
-- child 2 en: On [10^12, 10^15] the same one-sided bound holds.
theorem Conjectures.Cuts.Cut91d91f83a8f1ab8459a49984
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
