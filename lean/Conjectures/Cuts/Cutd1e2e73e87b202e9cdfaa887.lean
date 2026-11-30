import Mathlib

-- child 1 zh: 在 log x ≤ 1500 的前半对数段上，ψ 单侧上界成立。
-- child 1 en: On the first half of the logarithmic range, log x <= 1500, the one-sided upper bound holds.
-- child 2 zh: 在 1500 ≤ log x ≤ 3000 的后半段上，同一上界成立。
-- child 2 en: The same bound holds on the second half, 1500 <= log x <= 3000.

theorem Conjectures.Cuts.Cutd1e2e73e87b202e9cdfaa887
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (1500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1) := by
  intro x hx hlog
  by_cases hcut : Real.log x ≤ 1500
  · exact h₁ x hx hcut
  · exact h₂ x hx (le_of_lt (lt_of_not_ge hcut)) hlog

