import Mathlib

/- L-goldbach-cut-6cc45a99c22ef7553891b682, module Conjectures.Cuts.Cut33fd694843685315db542690.
   child 1 zh: 对数不超过 500 时，psi 相对 x 的下亏损不超过给定余项。
   child 1 en: When the logarithm is at most five hundred the psi shortfall stays within the bound.
   child 2 zh: 对数介于 500 与 1000 之间时，同一亏损界成立。
   child 2 en: When the logarithm lies between five hundred and one thousand the same shortfall bound holds.
   child 3 zh: 对数介于 1000 与 1500 之间时，同一亏损界成立。
   child 3 en: When the logarithm lies between one thousand and fifteen hundred the same bound holds.
   The parent caps the logarithm at fifteen hundred, so the three children cut that cap into thirds. -/

theorem Conjectures.Cuts.Cut33fd694843685315db542690
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (500 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (500 : ℝ) < Real.log x1 → Real.log x1 ≤ (1000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1)
    (h₃ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (1000 : ℝ) < Real.log x1 → Real.log x1 ≤ (1500 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 hlow hcap
  by_cases ht1 : Real.log x1 ≤ (500 : ℝ)
  · exact h₁ x1 hlow ht1
  · by_cases ht2 : Real.log x1 ≤ (1000 : ℝ)
    · exact h₂ x1 hlow (not_le.mp ht1) ht2
    · exact h₃ x1 hlow (not_le.mp ht2) hcap
