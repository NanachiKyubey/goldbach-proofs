import Mathlib

-- Halving the RH-conditional second-moment tail x2 >= 10^19 at 10^23. Both halves keep the
-- Riemann hypothesis antecedent and every x3 hypothesis unchanged.
-- Source: frozen statement of L-goldbach-cut-68d1ccf7423b10d34ac0cf83.
-- child 1 zh: RH 条件下 10^19 <= x2 <= 10^23 的 Chebyshev theta 二阶矩估计。
-- child 1 en: RH-conditional Chebyshev theta second-moment estimate for 10^19 <= x2 <= 10^23.
-- child 2 zh: RH 条件下 x2 >= 10^23 的 Chebyshev theta 二阶矩估计。
-- child 2 en: RH-conditional Chebyshev theta second-moment estimate for x2 >= 10^23.

theorem Conjectures.Cuts.Cut0fbffecfa6f930e3642f2b55
    (h₁ : (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (10 : ℝ) ^ (19 : ℕ) ≤ x2 → x2 ≤ (10 : ℝ) ^ (23 : ℕ) → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x9 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x9) - Chebyshev.theta x9 - x3 * x9) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)))
    (h₂ : (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (10 : ℝ) ^ (23 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x9 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x9) - Chebyshev.theta x9 - x3 * x9) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ))) :
    (RiemannHypothesis → ∀ (x2 x3 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x2 → (10 : ℝ) ^ (19 : ℕ) ≤ x2 → (0 : ℝ) < x3 → x3 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → (1 : ℝ) < x3 * x2 → ∫ (x9 : ℝ) in (1 : ℝ)..x2, (Chebyshev.theta (((1 : ℝ) + x3) * x9) - Chebyshev.theta x9 - x3 * x9) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x3 * Real.log ((20001 / 10000 : ℝ) / x3) * x2 ^ (2 : ℕ)) := by
  intro hRH x2 x3 a0 a1 a2 a3 a4
  by_cases h : x2 ≤ (10 : ℝ) ^ (23 : ℕ)
  · exact h₁ hRH x2 x3 a0 a1 h a2 a3 a4
  · exact h₂ hRH x2 x3 a0 (le_of_lt (not_le.mp h)) a2 a3 a4
