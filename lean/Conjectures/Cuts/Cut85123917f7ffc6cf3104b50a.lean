import Mathlib.NumberTheory.Chebyshev

/-
child 1 zh: 在带 10^19 ≤ x ≤ e^3000 且 1500 ≤ log x 上，von Mangoldt 求和的误差只有一个上界：psi(x) - x ≤ 875e-9 * x / log x。
child 1 en: On the band 10^19 ≤ x ≤ e^3000 with 1500 ≤ log x, the von Mangoldt sum error only needs an upper bound: psi(x) - x ≤ 875e-9 * x / log x.
child 2 zh: 在同一条带上，同一个误差只需要一个下界：-(875e-9 * x / log x) ≤ psi(x) - x。
child 2 en: On the same band the same error only needs a lower bound: -(875e-9 * x / log x) ≤ psi(x) - x.
-/

theorem Conjectures.Cuts.Cut85123917f7ffc6cf3104b50a
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (1500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3000 : ℝ) →
      Chebyshev.psi x1 - x1 ≤ 875e-9 * x1 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (1500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3000 : ℝ) →
      -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (1500 : ℝ) ≤ Real.log x1 → Real.log x1 ≤ (3000 : ℝ) →
      |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  intro x hx h1 h2
  by_cases h : 0 ≤ Chebyshev.psi x - x
  · rw [abs_of_nonneg h]
    exact h₁ x hx h1 h2
  · rw [abs_of_neg (lt_of_not_ge h)]
    simpa only [neg_neg] using neg_le_neg (h₂ x hx h1 h2)
