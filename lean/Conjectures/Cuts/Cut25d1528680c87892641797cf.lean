import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- child 1 zh: 小范围：原有条件下再加 x1 ≤ (10 : ℝ) ^ (11 : ℕ)。
-- child 1 en: Small range: the same hypotheses plus x1 ≤ (10 : ℝ) ^ (11 : ℕ).
-- child 2 zh: 大范围：原有条件下再加 (10 : ℝ) ^ (11 : ℕ) ≤ x1。
-- child 2 en: Large range: the same hypotheses plus (10 : ℝ) ^ (11 : ℕ) ≤ x1.

theorem Conjectures.Cuts.Cut25d1528680c87892641797cf
    (h₁ : ∀ (x1 : ℝ),  (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ),  (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → (10 : ℝ) ^ (11 : ℕ) ≤ x1 → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h1 h2
  by_cases hcut : x1 ≤ (10 : ℝ) ^ (11 : ℕ)
  · exact h₁ x1 h1 h2 hcut
  · exact h₂ x1 h1 h2 (le_of_lt (lt_of_not_ge hcut))
