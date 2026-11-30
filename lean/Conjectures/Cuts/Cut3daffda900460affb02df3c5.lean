import Mathlib

-- Halving the RH-conditional second-moment band 10^13 <= x2 <= 10^19 at 10^16. The Riemann
-- hypothesis antecedent and all x3 hypotheses are carried by both halves unchanged.
-- Source: frozen statement of L-goldbach-cut-dcf35a601603ee5df7dc8828.
-- child 1 zh: RH 条件下 10^13 <= x2 <= 10^16 的 Chebyshev theta 二阶矩估计。
-- child 1 en: RH-conditional Chebyshev theta second-moment estimate for 10^13 <= x2 <= 10^16.
-- child 2 zh: RH 条件下 10^16 <= x2 <= 10^19 的 Chebyshev theta 二阶矩估计。
-- child 2 en: RH-conditional Chebyshev theta second-moment estimate for 10^16 <= x2 <= 10^19.

theorem Conjectures.Cuts.Cut3daffda900460affb02df3c5
    (h₁ : (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (16 : ℕ) → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x9 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x9) - Chebyshev.theta x9 - x3 * x9) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)))
    (h₂ : (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (16 : ℕ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x9 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x9) - Chebyshev.theta x9 - x3 * x9) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ))) :
    (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x9 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x9) - Chebyshev.theta x9 - x3 * x9) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)) := by
  intro hRH x2 x3 a0 a1 a2 a3 a4
  by_cases h : x2 ≤ (10 : ℝ) ^ (16 : ℕ)
  · exact h₁ hRH x2 x3 a0 h a2 a3 a4
  · exact h₂ hRH x2 x3 (le_of_lt (not_le.mp h)) a1 a2 a3 a4
