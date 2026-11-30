import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-- Split the admissible range (10^15, 10^17] of the variable at its geometric midpoint
10^16: the lower half and the upper half together cover the whole range. -/
theorem Conjectures.Cuts.Cut0cbb5256caffb1012ebad294
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → ¬ x1 ≤ (10 : ℝ) ^ (16 : ℕ) → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 h1a h1b
  by_cases h : x1 ≤ (10 : ℝ) ^ (16 : ℕ)
  · exact h1 x1 h1a h
  · exact h2 x1 h1a h h1b
