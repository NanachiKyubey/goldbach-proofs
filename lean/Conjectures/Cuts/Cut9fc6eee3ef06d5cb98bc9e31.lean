import Mathlib

-- premise 1 zh：这个引理在阈值以下的一段
-- premise 1 en: the same claim restricted to the band below the threshold
-- premise 2 zh：这个引理在阈值以上的一段
-- premise 2 en: the same claim restricted to the band above the threshold
theorem Conjectures.Cuts.Cut9fc6eee3ef06d5cb98bc9e31
    (t1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → (750 : ℝ) ≤ Real.log x1 → x1 ≤ ((1000000 : ℝ)) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1)
    (t2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → (750 : ℝ) ≤ Real.log x1 → ((1000000 : ℝ)) < x1 → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → (750 : ℝ) ≤ Real.log x1 → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h1 h2 h3
  by_cases hT : x1 ≤ ((1000000 : ℝ))
  · exact t1 x1 h1 h2 h3 hT
  · exact t2 x1 h1 h2 h3 (lt_of_not_ge hT)
