import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-- Split the admissible range (10^17, 10^19] of the variable at its geometric midpoint
10^18: the lower half and the upper half together cover the whole range. -/
theorem Conjectures.Cuts.Cut3a729d38e7ced9abef6b04c3
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) < x1 → ¬ x1 ≤ (10 : ℝ) ^ (18 : ℕ) → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 h1a h1b
  by_cases h : x1 ≤ (10 : ℝ) ^ (18 : ℕ)
  · exact h1 x1 h1a h
  · exact h2 x1 h1a h h1b
