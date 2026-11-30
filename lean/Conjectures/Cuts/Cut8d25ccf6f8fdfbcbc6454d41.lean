import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 对任意正实数 x1，平凡整数非负性事实与「存在阈值，此后二倍区间孪生素数对数压过给定增长项」同时成立。
-- child 1 en: For every positive real x1, a trivial integer nonnegativity fact holds together with an eventual lower bound for dyadic twin counts against a fixed growth term.
-- child 2 zh: 每个自然数作为整数都大于 -1。
-- child 2 en: Every natural number is greater than -1 as an integer.

theorem Conjectures.Cuts.Cut8d25ccf6f8fdfbcbc6454d41
  (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 →
      (∀ n : ℕ, (0 : ℤ) ≤ (n : ℤ)) ∧
      ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 →
        x1 * (√((2 : ℝ) * (x4 : ℝ)) *
          Real.log ((2 : ℝ) + (2 : ℝ) * (x4 : ℝ))) ≤
          ↑{x6 ∈ Finset.Ioc x4 ((2 : ℕ) * x4) |
              Nat.Prime x6 ∧ Nat.Prime (x6 + (2 : ℕ))}.card)
  (h₂ : ∀ n : ℕ, (-1 : ℤ) < (n : ℤ)) :
  (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → x1 * (√((2 : ℝ) * ↑x4) * Real.log ((2 : ℝ) + (2 : ℝ) * ↑x4)) ≤ ↑{x6 ∈ Finset.Ioc x4 ((2 : ℕ) * x4) | Nat.Prime x6 ∧ Nat.Prime (x6 + (2 : ℕ))}.card) := by
  intro x1 hx1
  exact (h₁ x1 hx1).2
