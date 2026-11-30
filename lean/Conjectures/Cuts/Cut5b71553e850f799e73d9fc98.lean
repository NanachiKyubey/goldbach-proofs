import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- child 1 zh: 小范围：原有条件下再加 x1 ≤ (10 : ℝ) ^ (14 : ℕ)。
-- child 1 en: Small range: the same hypotheses plus x1 ≤ (10 : ℝ) ^ (14 : ℕ).
-- child 2 zh: 大范围：原有条件下再加 (10 : ℝ) ^ (14 : ℕ) ≤ x1。
-- child 2 en: Large range: the same hypotheses plus (10 : ℝ) ^ (14 : ℕ) ≤ x1.

theorem Conjectures.Cuts.Cut5b71553e850f799e73d9fc98
    (h₁ : ∀ (x1 : ℝ),  (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ),  (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → (10 : ℝ) ^ (14 : ℕ) ≤ x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h1 h2
  by_cases hcut : x1 ≤ (10 : ℝ) ^ (14 : ℕ)
  · exact h₁ x1 h1 h2 hcut
  · exact h₂ x1 h1 h2 (le_of_lt (lt_of_not_ge hcut))
