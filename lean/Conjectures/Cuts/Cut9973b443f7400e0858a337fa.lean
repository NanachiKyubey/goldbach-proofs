import Mathlib

-- child 1 zh: 当二进区间 (X, 2X] 内所有 n^2 + 1 的素因子都满足 p^100000 ≤ n^132301 时，受限冯·曼戈尔特除数和至少为 2 X log X。
-- child 1 en: If every prime divisor of n^2 + 1 for n in (X, 2X] satisfies p^100000 ≤ n^132301, then the restricted von Mangoldt divisor sum is at least 2 X log X.
-- child 2 zh: 对任意上界 B，存在 X ≥ max B 1，使得二进区间 (X, 2X] 上受限冯·曼戈尔特除数和严格小于 2 X log X。
-- child 2 en: For every bound B there exists X ≥ max B 1 such that the restricted von Mangoldt divisor sum over (X, 2X] is strictly less than 2 X log X.

theorem Conjectures.Cuts.Cut9973b443f7400e0858a337fa
    (h₁ : ∀ X : ℕ, 1 ≤ X →
      (∀ n ∈ Finset.Ioc X (2 * X), ∀ p : ℕ, Nat.Prime p → p ∣ n ^ 2 + 1 → p ^ 100000 ≤ n ^ 132301) →
      2 * (X : ℝ) * Real.log (X : ℝ) ≤
        ∑ n ∈ Finset.Ioc X (2 * X),
          ∑ d ∈ (n ^ 2 + 1).divisors with d ^ 100000 ≤ (2 * X) ^ 132301 ∨ ¬ Nat.Prime d,
            ArithmeticFunction.vonMangoldt d)
    (h₂ : ∀ B : ℕ, ∃ X : ℕ, max B 1 ≤ X ∧
      (∑ n ∈ Finset.Ioc X (2 * X),
        ∑ d ∈ (n ^ 2 + 1).divisors with d ^ 100000 ≤ (2 * X) ^ 132301 ∨ ¬ Nat.Prime d,
          ArithmeticFunction.vonMangoldt d) <
      2 * (X : ℝ) * Real.log (X : ℝ)) : (∀ B : ℕ, ∃ n p : ℕ, B < n ∧ Nat.Prime p ∧ p ∣ n ^ 2 + 1 ∧ n ^ 132301 < p ^ 100000) := by
  intro B
  obtain ⟨X, hX, hlt⟩ := h₂ B
  have hB : B ≤ X := le_trans (le_max_left B 1) hX
  have h1 : 1 ≤ X := le_trans (le_max_right B 1) hX
  by_contra hno
  have hall : ∀ n ∈ Finset.Ioc X (2 * X), ∀ p : ℕ, Nat.Prime p → p ∣ n ^ 2 + 1 →
      p ^ 100000 ≤ n ^ 132301 := by
    intro n hn p hp hdvd
    by_contra hgt
    exact hno ⟨n, p, lt_of_le_of_lt hB (Finset.mem_Ioc.mp hn).1, hp, hdvd, Nat.lt_of_not_ge hgt⟩
  exact not_le_of_gt hlt (h₁ X h1 hall)
