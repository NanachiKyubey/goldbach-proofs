import Mathlib

-- child 1 zh: 下半段 10^10 ≤ x ≤ 10^12 的单侧 psi 误差上界，可由零自由区计算给出。
-- child 2 zh: 上半段 10^12 ≤ x ≤ 10^15 的单侧 psi 误差上界，由显式零点表给出。

theorem Conjectures.Cuts.Cut12638e8206b1a45def03433e
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  by_cases h : x1 ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact h₁ x1 hlo h
  · exact h₂ x1 (le_of_not_ge h) hhi
