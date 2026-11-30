import Mathlib

-- premise 1 zh：下半段，x 不超过 5·10^10
-- premise 1 en: the lower half, x up to 5*10^10
-- premise 2 zh：上半段，x 超过 5·10^10
-- premise 2 en: the upper half, x beyond 5*10^10
theorem Conjectures.Cuts.Cut6531da75afb36cff625c4d7a
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → x1 ≤ (50000000000 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → (50000000000 : ℝ) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h10 h11
  by_cases hT : x1 ≤ (50000000000 : ℝ)
  · exact h1 x1 h10 h11 hT
  · exact h2 x1 h10 h11 (lt_of_not_ge hT)
