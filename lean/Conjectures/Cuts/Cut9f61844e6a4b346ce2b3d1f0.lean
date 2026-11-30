import Mathlib

-- child 1 zh: 在过渡段低半段 log x <= 1500 上，psi 误差界成立。
-- child 1 en: The psi error bound holds on the lower half log x <= 1500.
-- child 2 zh: 在过渡段高半段 1500 < log x <= 3000 上，psi 误差界成立。
-- child 2 en: The psi error bound holds on the upper half 1500 < log x <= 3000.

theorem Conjectures.Cuts.Cut9f61844e6a4b346ce2b3d1f0
    (h₁ : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 →
      Real.log x1 ≤ (1500 : ℝ) →
      |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 →
      (1500 : ℝ) < Real.log x1 →
      Real.log x1 ≤ (3000 : ℝ) →
      |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 →
      Real.log x1 ≤ (3000 : ℝ) →
      |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  intro x hx hlog
  by_cases h : Real.log x ≤ (1500 : ℝ)
  · exact h₁ x hx h
  · exact h₂ x hx (lt_of_not_ge h) hlog
