import Mathlib

-- child 1 zh: 误差非负的退化分支，左端非正，界自动成立。
-- child 2 zh: 误差为负的核心分支。

theorem Conjectures.Cuts.Cuta5b55b0be1164085fe47ca71
    (h₁ : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → 0 ≤ Chebyshev.theta x1 - x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Chebyshev.theta x1 - x1 < 0 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) := by
  intro x1 h1 h2
  by_cases h : 0 ≤ Chebyshev.theta x1 - x1
  · exact h₁ x1 h1 h2 h
  · have hneg : Chebyshev.theta x1 - x1 < 0 := lt_of_not_ge h
    exact h₂ x1 h1 h2 hneg
