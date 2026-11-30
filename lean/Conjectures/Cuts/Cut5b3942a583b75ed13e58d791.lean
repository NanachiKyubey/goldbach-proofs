import Mathlib

-- child 1 zh: 零界情形
-- child 1 en: zero-bound case
-- child 2 zh: 正界情形
-- child 2 en: positive-bound case

theorem Conjectures.Cuts.Cut5b3942a583b75ed13e58d791
    (h₁ : ∀ B : ℕ, B = 0 → ∃ x : ℕ, B < x ∧
      ∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ (n ^ 2 + 1).divisors with
        d ^ 1000 ≤ (2 * x) ^ 1323 ∨ ¬Nat.Prime d, ArithmeticFunction.vonMangoldt d <
      ∑ n ∈ Finset.Ioc x (2 * x), Real.log ((n ^ 2 + 1 : ℕ) : ℝ))
    (h₂ : ∀ B : ℕ, B ≠ 0 → ∃ x : ℕ, B < x ∧
      ∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ (n ^ 2 + 1).divisors with
        d ^ 1000 ≤ (2 * x) ^ 1323 ∨ ¬Nat.Prime d, ArithmeticFunction.vonMangoldt d <
      ∑ n ∈ Finset.Ioc x (2 * x), Real.log ((n ^ 2 + 1 : ℕ) : ℝ)) :
    (∀ B : ℕ, ∃ x : ℕ, B < x ∧
      ∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ (n ^ 2 + 1).divisors with
        d ^ 1000 ≤ (2 * x) ^ 1323 ∨ ¬Nat.Prime d, ArithmeticFunction.vonMangoldt d <
      ∑ n ∈ Finset.Ioc x (2 * x), Real.log ((n ^ 2 + 1 : ℕ) : ℝ)) := by
  intro B
  by_cases h : B = 0
  · exact h₁ B h
  · exact h₂ B h
