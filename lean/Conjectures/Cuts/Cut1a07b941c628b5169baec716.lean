import Mathlib

theorem Conjectures.Cuts.Cut1a07b941c628b5169baec716 (h1 : (∀ (x1 : ℝ), x1 ≤ (0 : ℝ) → (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)) (h2 : (∀ (x1 : ℝ), (1 : ℝ) ≤ x1 → (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)) : (∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 hA hB
  by_cases h : x1 ≤ 0
  · exact h1 x1 h hA hB
  · exact h2 x1 (by linarith) hA hB

