import Mathlib

-- Logarithmic range split of the one-sided Chebyshev theta lower bound.
-- Splitting the published window at log x = 3500 keeps both halves inside one table each.
-- child 1 zh: 在 3000 <= log x <= 3500 的一段上给出该单侧 theta 下界。
-- child 1 en: The one-sided theta lower bound on the lower logarithmic window.
-- child 2 zh: 在 3500 <= log x <= 4000 的一段上给出同一单侧 theta 下界。
-- child 2 en: The same bound on the upper logarithmic window.

theorem Conjectures.Cuts.Cut9a4d32596e9723dffbbe0219
    (h₁ : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3500 : ℝ) → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (4000 : ℝ) → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (4000 : ℝ) → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) := by
  intro x1 hx hx' hlow hhigh
  by_cases hl : Real.log x1 ≤ (3500 : ℝ)
  · exact h₁ x1 hx hx' hlow hl
  · push Not at hl
    exact h₂ x1 hx hx' (le_of_lt hl) hhigh
