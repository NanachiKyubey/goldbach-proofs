import Mathlib

-- child 1 zh: ψ 误差在 (3·10^9, 6·10^9] 上不超过 0.94√x。
-- child 1 en: On (3*10^9, 6*10^9] the psi error stays at most 0.94 sqrt(x).
-- child 2 zh: ψ 误差在 [6·10^9, 10^10] 上不超过 0.94√x。
-- child 2 en: On [6*10^9, 10^10] the same bound holds.
theorem Conjectures.Cuts.Cut9fd90eb720110cf26ba8e5af
    (h₁ : ∀ (x1 : ℝ), (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (6 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (6 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (3 : ℝ) * (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (6 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
