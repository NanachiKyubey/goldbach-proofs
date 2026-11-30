import Mathlib

-- child 1 zh: 过渡段的低半段 log x ≤ 1500 上该 ψ 误差界成立。
-- child 1 en: The psi error bound holds on the lower half log x <= 1500 of the transition range.
-- child 2 zh: 过渡段的高半段 1500 ≤ log x ≤ 3000 上该 ψ 误差界成立。
-- child 2 en: The psi error bound holds on the upper half 1500 <= log x <= 3000 of the transition range.
theorem Conjectures.Cuts.Cut089bd328b21d9d3500392eec
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (1500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3000 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  intro x hx hlog
  by_cases h : Real.log x ≤ (1500 : ℝ)
  · exact h₁ x hx h
  · exact h₂ x hx (le_of_lt (not_le.mp h)) hlog
