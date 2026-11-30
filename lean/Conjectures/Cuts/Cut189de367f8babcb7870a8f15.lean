import Mathlib.NumberTheory.Chebyshev

-- child 1 zh: 在过渡段低半段 10^19 ≤ x 且 log x ≤ 1500 上，von Mangoldt 求和误差的正半部只需要一个上界：psi(x) - x ≤ 875e-9 * x / log x。
-- child 1 en: On the low half of the transition band, 10^19 <= x with log x <= 1500, the positive part of the von Mangoldt sum error only needs an upper bound: psi(x) - x <= 875e-9 * x / log x.
-- child 2 zh: 在同一条带上，同一个误差只需要一个下界：-(875e-9 * x / log x) ≤ psi(x) - x。
-- child 2 en: On the same band the same error only needs a lower bound: -(875e-9 * x / log x) <= psi(x) - x.

theorem Conjectures.Cuts.Cut189de367f8babcb7870a8f15
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) →
      Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) →
      -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) →
      |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  intro x hx h1
  by_cases h : 0 ≤ Chebyshev.psi x - x
  · rw [abs_of_nonneg h]
    exact h₁ x hx h1
  · rw [abs_of_neg (lt_of_not_ge h)]
    simpa only [neg_neg] using neg_le_neg (h₂ x hx h1)
