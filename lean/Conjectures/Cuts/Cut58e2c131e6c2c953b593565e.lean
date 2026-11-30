import Mathlib

-- child 1 zh: [10^10, 10^14] 上 ψ 误差不超过 0.94√x 且 x ≥ 0。
-- child 1 en: On [10^10, 10^14] the psi error is at most 0.94 sqrt(x) and x >= 0.
-- child 2 zh: [10^14, 10^19] 上同一结论成立。
-- child 2 en: The same conclusion holds on [10^14, 10^19].
theorem Conjectures.Cuts.Cut58e2c131e6c2c953b593565e
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (14 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
