import Mathlib

-- child 1 zh: 若区间内没有超过阈值的素因子，受限的冯·曼戈尔特除数和给出对数和的上界。
-- child 1 en: In the absence of prime factors above the threshold, the restricted von Mangoldt divisor sum bounds the logarithmic sum from above.
-- child 2 zh: 对任意大的区间起点，受限的冯·曼戈尔特除数和严格小于对数和。
-- child 2 en: At arbitrarily large interval starts, the restricted von Mangoldt divisor sum is strictly smaller than the logarithmic sum.

theorem Conjectures.Cuts.Cut3518a78d6c3ef2389da9b421
    (h₁ : ∀ X : ℕ, 1 ≤ X →
      (∀ n ∈ Finset.Ioc X (2 * X), ∀ p : ℕ, Nat.Prime p → p ∣ n ^ 2 + 1 → p ^ 1000 ≤ n ^ 1323) →
      ∑ n ∈ Finset.Ioc X (2 * X), Real.log ((n ^ 2 + 1 : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.Ioc X (2 * X),
          ∑ d ∈ (n ^ 2 + 1).divisors.filter (fun d => d ^ 1000 ≤ (2 * X) ^ 1323 ∨ ¬ Nat.Prime d),
            ArithmeticFunction.vonMangoldt d)
    (h₂ : ∀ B : ℕ, ∃ X : ℕ, B < X ∧
      ∑ n ∈ Finset.Ioc X (2 * X),
        ∑ d ∈ (n ^ 2 + 1).divisors.filter (fun d => d ^ 1000 ≤ (2 * X) ^ 1323 ∨ ¬ Nat.Prime d),
          ArithmeticFunction.vonMangoldt d <
        ∑ n ∈ Finset.Ioc X (2 * X), Real.log ((n ^ 2 + 1 : ℕ) : ℝ)) :
    (∀ B : ℕ, ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 1323 < p ^ 1000) := by
  intro B
  obtain ⟨X, hBX, hlt⟩ := h₂ B
  by_contra hno
  have hall : ∀ n ∈ Finset.Ioc X (2 * X), ∀ p : ℕ,
      Nat.Prime p → p ∣ n ^ 2 + 1 → p ^ 1000 ≤ n ^ 1323 := by
    intro n hn p hp hdvd
    have hXn : X < n := (Finset.mem_Ioc.mp hn).1
    by_contra hgt
    exact hno ⟨n, p, by omega, hp, hdvd, by omega⟩
  have hle := h₁ X (by omega) hall
  exact not_lt_of_ge hle hlt
