import Mathlib

-- child 1 zh: ψ 误差在 [10^6, 10^8] 上不超过 0.94√x。
-- child 1 en: On [10^6, 10^8] the psi error stays at most 0.94 sqrt(x).
-- child 2 zh: ψ 误差在 [10^8, 10^10] 上不超过 0.94√x。
-- child 2 en: On [10^8, 10^10] the psi error stays at most 0.94 sqrt(x).
theorem Conjectures.Cuts.Cut892734562c9338c0b9d8918f
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
