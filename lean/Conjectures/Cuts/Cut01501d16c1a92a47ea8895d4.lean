import Mathlib

-- child 1 zh: 在 log x ≤ 1500 的前半对数段上，ψ 单侧下界成立。
-- child 1 en: On the first half of the logarithmic range, log x <= 1500, the one-sided lower bound holds.
-- child 2 zh: 在 1500 ≤ log x ≤ 3000 的后半段上，同一下界成立。
-- child 2 en: The same bound holds on the second half, 1500 <= log x <= 3000.

theorem Conjectures.Cuts.Cut01501d16c1a92a47ea8895d4
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (1500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hx hlog
  by_cases hcut : Real.log x ≤ 1500
  · exact h₁ x hx hcut
  · exact h₂ x hx (le_of_lt (lt_of_not_ge hcut)) hlog

