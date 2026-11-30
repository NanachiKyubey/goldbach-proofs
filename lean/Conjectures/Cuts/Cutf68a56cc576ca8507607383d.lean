import Mathlib

-- child 1 zh: 在 [10^14, 5×10^14] 上，单侧切比雪夫误差由 0.94√x 控制。
-- child 1 en: On [10^14, 5 * 10^14] the one-sided Chebyshev error is bounded by 0.94 sqrt x.
-- child 2 zh: 在 [5×10^14, √10·10^14] 上，同一切比雪夫误差由 0.94√x 控制。
-- child 2 en: On [5 * 10^14, sqrt 10 * 10^14] the same Chebyshev error is bounded by 0.94 sqrt x.

theorem Conjectures.Cuts.Cutf68a56cc576ca8507607383d
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → x1 ≤ √(10 : ℝ) * (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x h1 h2 h3
  by_cases h : x ≤ (5 : ℝ) * (10 : ℝ) ^ (14 : ℕ)
  · exact h₁ x h1 h2 h3 h
  · exact h₂ x h1 h2 h3 (le_of_lt (lt_of_not_ge h))
