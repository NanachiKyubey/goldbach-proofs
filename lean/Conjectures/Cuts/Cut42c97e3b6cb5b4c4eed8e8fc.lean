import Mathlib

-- premise 1 zh：这个引理在阈值以下的一段
-- premise 1 en: the same claim restricted to the band below the threshold
-- premise 2 zh：这个引理在阈值以上的一段
-- premise 2 en: the same claim restricted to the band above the threshold
theorem Conjectures.Cuts.Cut42c97e3b6cb5b4c4eed8e8fc
    (t1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → x1 ≤ ((1000000 : ℝ)) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (t2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → ((1000000 : ℝ)) < x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 h1 h2
  by_cases hT : x1 ≤ ((1000000 : ℝ))
  · exact t1 x1 h1 h2 hT
  · exact t2 x1 h1 h2 (lt_of_not_ge hT)
