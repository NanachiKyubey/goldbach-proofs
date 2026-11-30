import Mathlib

-- child 1 zh: 下半段 10^10 到 10^11 上的 psi 单侧下界。
-- child 2 zh: 上半段 10^11 到 10^12 上的 psi 单侧下界。

theorem Conjectures.Cuts.Cut1e2d4359fe05a438a261b0dc
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) →
      x1 - Chebyshev.psi x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  by_cases h : x1 ≤ (10 : ℝ) ^ (11 : ℕ)
  · exact h₁ x1 hlo h
  · exact h₂ x1 (le_of_lt (lt_of_not_ge h)) hhi
