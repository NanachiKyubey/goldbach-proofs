import Mathlib

-- premise 1 zh：下半段，x 不超过 3·10^7
-- premise 1 en: the lower half, x up to 3*10^7
-- premise 2 zh：上半段，x 超过 3·10^7
-- premise 2 en: the upper half, x beyond 3*10^7
theorem Conjectures.Cuts.Cutbcd4ac70ae24518b8cef5bc1
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (30000000 : ℝ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h2 : ∀ (x1 : ℝ), (30000000 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h6 h8
  by_cases hmid : x1 ≤ (30000000 : ℝ)
  · exact h1 x1 h6 hmid
  · exact h2 x1 (lt_of_not_ge hmid) h8
