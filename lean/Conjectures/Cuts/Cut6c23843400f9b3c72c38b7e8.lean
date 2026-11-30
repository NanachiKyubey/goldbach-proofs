import Mathlib

-- child 1 zh: 对数下半段 log x ≤ 4500 的 theta 显式误差界。
-- child 2 zh: 对数上半段 4500 ≤ log x ≤ 6000 的同一界。

theorem Conjectures.Cuts.Cut6c23843400f9b3c72c38b7e8
    (h₁ : ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (6000 : ℝ) → Real.log x1 ≤ (4500 : ℝ) → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1)
    (h₂ : ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (6000 : ℝ) → (4500 : ℝ) ≤ Real.log x1 → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) :
    (∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (6000 : ℝ) → |Chebyshev.theta x1 - x1| ≤ 9e-7 * x1 / Real.log x1) := by
  intro x1 h1 h2 h3
  by_cases h : Real.log x1 ≤ (4500 : ℝ)
  · exact h₁ x1 h1 h2 h3 h
  · have hge : (4500 : ℝ) ≤ Real.log x1 := by
      by_contra hc
      push_neg at hc
      exact h hc.le
    exact h₂ x1 h1 h2 h3 hge
