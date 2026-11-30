import Mathlib

-- premise 1 zh：下半段，x 不超过 10^9
-- premise 1 en: the lower half, x up to 10^9
-- premise 2 zh：上半段，x 超过 10^9
-- premise 2 en: the upper half, x beyond 10^9
theorem Conjectures.Cuts.Cutc1292d44a90af17f3ff2e756
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → (10 : ℝ) ^ (9 : ℕ) ≤ x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → (10 : ℝ) ^ (9 : ℕ) ≤ x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → (10 : ℝ) ^ (9 : ℕ) ≤ x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h8 h10 h9
  by_cases hmid : x1 ≤ (10 : ℝ) ^ (9 : ℕ)
  · exact h1 x1 h8 hmid h9
  · exact h2 x1 (lt_of_not_ge hmid) h10 h9
