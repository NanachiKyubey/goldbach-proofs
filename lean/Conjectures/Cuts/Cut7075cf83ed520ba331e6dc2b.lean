import Mathlib

-- child 1 zh: (10^9, 5·10^9] 上 ψ 误差不超过 0.94√x 且 x ≥ 0。
-- child 1 en: On (10^9, 5*10^9] the psi error is at most 0.94 sqrt(x) and x >= 0.
-- child 2 zh: [5·10^9, 10^10] 上同一结论成立。
-- child 2 en: The same conclusion holds on [5*10^9, 10^10].
theorem Conjectures.Cuts.Cut7075cf83ed520ba331e6dc2b
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
