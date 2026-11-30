import Mathlib

-- child 1 zh: ψ 误差在 [10^12, 10^13] 上不超过 0.94√x。
-- child 1 en: On [10^12, 10^13] the psi error stays at most 0.94 sqrt(x).
-- child 2 zh: ψ 误差在 [10^13, 10^14] 上不超过 0.94√x。
-- child 2 en: On [10^13, 10^14] the same bound holds.
theorem Conjectures.Cuts.Cutec5e5cdb311c8214839d559d
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (13 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
