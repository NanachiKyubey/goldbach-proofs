import Mathlib

-- child 1 zh: 6000 ≤ log x ≤ 12000 段的 theta 显式误差界。
-- child 2 zh: log x ≥ 12000 尾段的同一界。

theorem Conjectures.Cuts.Cut66abcd4a2a3cf561834b6075
    (h₁ : ∀ x1 > (2 : ℝ), (6000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (12000 : ℝ) → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1)
    (h₂ : ∀ x1 > (2 : ℝ), (6000 : ℝ) ≤ Real.log x1 → (12000 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) :
    (∀ x1 > (2 : ℝ), (6000 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) := by
  intro x1 h1 h2
  by_cases h : Real.log x1 ≤ (12000 : ℝ)
  · exact h₁ x1 h1 h2 h
  · have hge : (12000 : ℝ) ≤ Real.log x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 hge
