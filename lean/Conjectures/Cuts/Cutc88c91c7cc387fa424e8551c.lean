import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 存在自然数阈值 N，使二倍区间内按 log 平方归一化的孪生素数对数在 N 之后由下界控制；并附带一个平凡的整数非负性事实。
-- child 1 en: There is a natural threshold N after which the log-square-normalized dyadic twin count is bounded below, together with a trivial integer nonnegativity fact.
-- child 2 zh: 每个自然数作为整数都大于 -1。
-- child 2 en: Every natural number is greater than -1 as an integer.

theorem Conjectures.Cuts.Cutc88c91c7cc387fa424e8551c
  (h₁ : ∃ (N : ℕ),
      (∀ n : ℕ, (0 : ℤ) ≤ (n : ℤ)) ∧
      ∀ (x2 : ℕ), N ≤ x2 →
        (x2 : ℝ) / Real.log (x2 : ℝ) ^ (2 : ℕ) ≤
          ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) |
              Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card)
  (h₂ : ∀ n : ℕ, (-1 : ℤ) < (n : ℤ)) :
  (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ↑x2 / Real.log ↑x2 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x2 ((2 : ℕ) * x2) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  obtain ⟨N, _, hbound⟩ := h₁
  exact ⟨N, hbound⟩
