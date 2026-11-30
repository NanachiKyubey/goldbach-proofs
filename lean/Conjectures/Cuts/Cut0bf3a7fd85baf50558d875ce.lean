import Mathlib

-- child 1 zh: 在 [9e10, 6.4e11] 上单侧切比雪夫误差由 0.88√x 控制。
-- child 1 en: On [9e10, 6.4e11] the one-sided Chebyshev error is bounded by 0.88 sqrt x.
-- child 2 zh: 在 (6.4e11, 10^12] 上同一切比雪夫误差由 0.66√x 控制。
-- child 2 en: On (6.4e11, 10^12] the same one-sided Chebyshev error is bounded by 0.66 sqrt x.

theorem Conjectures.Cuts.Cut0bf3a7fd85baf50558d875ce
    (h₁ : ∀ (x1 : ℝ), (90000000000 : ℝ) ≤ x1 → x1 ≤ (640000000000 : ℝ) →
      Chebyshev.psi x1 - x1 ≤ (0.88 : ℝ) * √x1)
    (h₂ : ∀ (x1 : ℝ), (640000000000 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ (0.66 : ℝ) * √x1) :
    (∀ (x1 : ℝ), (90000000000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → Chebyshev.psi x1 - x1 ≤ (if x1 ≤ (640000000000 : ℝ) then 0.88 else 0.66) * √x1) := by
  intro x hx1 hx2
  by_cases h : x ≤ (640000000000 : ℝ)
  · rw [if_pos h]
    exact h₁ x hx1 h
  · rw [if_neg h]
    exact h₂ x (lt_of_not_ge h) hx2
