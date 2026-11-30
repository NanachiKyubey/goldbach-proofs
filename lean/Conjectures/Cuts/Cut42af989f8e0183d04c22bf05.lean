import Mathlib

-- child 1 zh: 下半个区间 10^9 到 1.5e9 的 psi 上侧误差界。
-- child 2 zh: 上半个区间 1.5e9 到 2e9 的 psi 上侧误差界。

theorem Conjectures.Cuts.Cut42af989f8e0183d04c22bf05
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  by_cases h : x1 ≤ (3 / 2 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact h₁ x1 hlo h
  · exact h₂ x1 (le_of_lt (lt_of_not_ge h)) hhi
