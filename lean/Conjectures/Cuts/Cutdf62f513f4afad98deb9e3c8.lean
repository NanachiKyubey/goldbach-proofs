import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-- Split the admissible range [10^10, 10^11] of the variable at its midpoint
(10^10 + 10^11) / 2: the lower half and the upper half together cover the whole range. -/
theorem Conjectures.Cuts.Cutdf62f513f4afad98deb9e3c8
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (11 : ℕ)) / 2 → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → ¬ x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (11 : ℕ)) / 2 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1)
    : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1 := by
  intro x1 h1a h1b
  by_cases h : x1 ≤ ((10 : ℝ) ^ (10 : ℕ) + (10 : ℝ) ^ (11 : ℕ)) / 2
  · exact h1 x1 h1a h
  · exact h2 x1 h1a h h1b
