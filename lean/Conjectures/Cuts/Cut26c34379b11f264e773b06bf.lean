import Mathlib

-- child 1 zh: [10^10, 10^14] 上 ψ 的单侧下界成立且 x ≥ 0。
-- child 1 en: On [10^10, 10^14] the one-sided lower bound for psi holds and x >= 0.
-- child 2 zh: [10^14, 10^19] 上同一结论成立。
-- child 2 en: The same conclusion holds on [10^14, 10^19].
theorem Conjectures.Cuts.Cut26c34379b11f264e773b06bf
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x hx hx'
  by_cases hcut : x ≤ (10 : ℝ) ^ (14 : ℕ)
  · exact h₁ x hx hcut
  · exact h₂ x (le_of_lt (lt_of_not_ge hcut)) hx'
