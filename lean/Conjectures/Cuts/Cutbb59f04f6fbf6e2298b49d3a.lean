import Mathlib

-- child 1 zh: 零界情形
-- child 1 en: zero-bound case
-- child 2 zh: 正界情形
-- child 2 en: positive-bound case

theorem Conjectures.Cuts.Cutbb59f04f6fbf6e2298b49d3a
    (h₁ : ∀ B : ℕ, B = 0 →
      let restricted := fun X : ℕ => ∑ n ∈ Finset.Ioc X (2 * X),
        ∑ d ∈ (n ^ 2 + 1).divisors with
          d ^ 100000 ≤ (2 * X) ^ 132301 ∨ ¬Nat.Prime d, ArithmeticFunction.vonMangoldt d
      ∃ X : ℕ, Max.max B 1 ≤ X ∧ restricted X < (2 : ℝ) * X * Real.log (X : ℝ))
    (h₂ : ∀ B : ℕ, B ≠ 0 →
      let restricted := fun X : ℕ => ∑ n ∈ Finset.Ioc X (2 * X),
        ∑ d ∈ (n ^ 2 + 1).divisors with
          d ^ 100000 ≤ (2 * X) ^ 132301 ∨ ¬Nat.Prime d, ArithmeticFunction.vonMangoldt d
      ∃ X : ℕ, Max.max B 1 ≤ X ∧ restricted X < (2 : ℝ) * X * Real.log (X : ℝ)) :
    (∀ B : ℕ, ∃ X : ℕ, Max.max B 1 ≤ X ∧
      ∑ n ∈ Finset.Ioc X (2 * X), ∑ d ∈ (n ^ 2 + 1).divisors with
        d ^ 100000 ≤ (2 * X) ^ 132301 ∨ ¬Nat.Prime d, ArithmeticFunction.vonMangoldt d <
      (2 : ℝ) * X * Real.log (X : ℝ)) := by
  intro B
  by_cases h : B = 0
  · exact h₁ B h
  · exact h₂ B h
