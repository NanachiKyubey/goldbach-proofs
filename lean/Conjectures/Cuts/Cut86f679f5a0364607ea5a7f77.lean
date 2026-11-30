import Mathlib

-- child 1 zh: ψ 误差在 [10^10, 10^15] 上不超过 0.94√x。
-- child 1 en: On [10^10, 10^15] the psi error stays at most 0.94 sqrt(x).
-- child 2 zh: ψ 误差在 [10^15, 10^19] 上不超过 0.94√x。
-- child 2 en: On [10^15, 10^19] the psi error stays at most 0.94 sqrt(x).
theorem Conjectures.Cuts.Cut86f679f5a0364607ea5a7f77
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
