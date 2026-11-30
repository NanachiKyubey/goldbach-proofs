import Mathlib

-- child 1 zh: ψ 误差在 [10^15, 10^16] 上不超过 0.94√x。
-- child 1 en: On [10^15, 10^16] the psi error stays at most 0.94 sqrt(x).
-- child 2 zh: ψ 误差在 [10^16, 10^17] 上不超过 0.94√x。
-- child 2 en: On [10^16, 10^17] the same bound holds.
theorem Conjectures.Cuts.Cute56be1add769c2d62694e409
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (16 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (16 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
