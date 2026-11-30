import Mathlib

-- child 1 zh: ψ 误差在 [10^10, 10^13] 上不超过 0.94√x。
-- child 1 en: On [10^10, 10^13] the psi error stays at most 0.94 sqrt(x).
-- child 2 zh: ψ 误差在 [10^13, 10^15] 上不超过 0.94√x。
-- child 2 en: On [10^13, 10^15] the same bound holds.
theorem Conjectures.Cuts.Cut73707b9cd9f889f94398a24c
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (13 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
