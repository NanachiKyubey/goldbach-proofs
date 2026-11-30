import Mathlib

-- child 1 zh: 误差非正的退化分支，右端非负，界自动成立。
-- child 2 zh: 误差为正的核心分支。

theorem Conjectures.Cuts.Cut200be527da2772a30a591aa8
    (h₁ : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Chebyshev.theta x1 - x1 ≤ 0 → Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → 0 < Chebyshev.theta x1 - x1 → Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1) := by
  intro x1 h1 h2
  by_cases h : Chebyshev.theta x1 - x1 ≤ 0
  · exact h₁ x1 h1 h2 h
  · have hpos : 0 < Chebyshev.theta x1 - x1 := lt_of_not_ge h
    exact h₂ x1 h1 h2 hpos
