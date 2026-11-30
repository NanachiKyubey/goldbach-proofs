import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-- Split the interval [10^9, 10^10] at 5000000000: the left half and the right half.
Together they cover the whole interval, so the parent follows. -/
theorem Conjectures.Cuts.Cutbc9fbd419194e4dd2ac76e2b
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (5000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → ¬ x1 ≤ (5000000000 : ℝ) → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 h1a h1b
  by_cases h : x1 ≤ (5000000000 : ℝ)
  · exact h1 x1 h1a h
  · exact h2 x1 h1a h h1b
