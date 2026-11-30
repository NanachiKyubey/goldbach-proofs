import Mathlib

-- child 1 zh: 对数下段 3000 ≤ log x ≤ 4000 上的单侧 theta 下界。
-- child 1 en: Lower logarithmic range 3000 <= log x <= 4000: the one-sided theta lower bound.
-- child 2 zh: 对数上段 log x > 4000 上的同一条单侧 theta 下界。
-- child 2 en: Upper logarithmic range log x > 4000: the same one-sided theta lower bound.

theorem Conjectures.Cuts.Cutdf7958e8c58a751b557c8ca7
    (h₁ : (∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (4000 : ℝ) → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1))
    (h₂ : (∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → (4000 : ℝ) < Real.log x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1)) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) := by
  intro x1 h1 h2 hlog
  by_cases h : Real.log x1 ≤ 4000
  · exact h₁ x1 h1 h2 hlog h
  · exact h₂ x1 h1 h2 hlog (lt_of_not_ge h)
