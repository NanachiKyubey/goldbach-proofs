import Mathlib

-- child 1 zh: 在 RH 与 10^13 ≤ x ≤ 10^16 的有限尺度段上成立该二阶矩估计。
-- child 1 en: Under RH the second-moment estimate holds on the finite range 10^13 ≤ x ≤ 10^16.
-- child 2 zh: 在 RH 与 x ≥ 10^16 的尾段上成立同一二阶矩估计。
-- child 2 en: Under RH the same estimate holds on the tail x ≥ 10^16.
theorem Conjectures.Cuts.Cuta79c164b597f97110ffdf7b8
    (h1 : RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (16 : ℕ) → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x8 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x8) - Chebyshev.theta x8 - x3 * x8) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ))
    (h2 : RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (16 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x8 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x8) - Chebyshev.theta x8 - x3 * x8) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)) :
    RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x8 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x8) - Chebyshev.theta x8 - x3 * x8) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ) := by
  intro hRH x2 x3 h13 h0 hdelta hlt
  by_cases h : x2 ≤ (10 : ℝ) ^ (16 : ℕ)
  · exact h1 hRH x2 x3 h13 h h0 hdelta hlt
  · exact h2 hRH x2 x3 (le_of_lt (lt_of_not_ge h)) h0 hdelta hlt
