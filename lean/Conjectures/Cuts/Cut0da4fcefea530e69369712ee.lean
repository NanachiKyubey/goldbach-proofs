import Mathlib

-- child 1 zh: [10^6, 10^7] 上 ψ 误差不超过 0.94√x。
-- child 1 en: On [10^6, 10^7] the psi error stays at most 0.94 sqrt(x).
-- child 2 zh: [10^7, 10^8] 上同一误差界成立。
-- child 2 en: On [10^7, 10^8] the same bound holds.
theorem Conjectures.Cuts.Cut0da4fcefea530e69369712ee
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (7 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (7 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (7 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
