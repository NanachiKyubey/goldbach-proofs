import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 存在正实数 C，使二倍区间内按 log 平方归一化的孪生素数对数最终至少为 C；并附带一个平凡的整数非负性事实。
-- child 1 en: There is a positive constant C giving an eventual lower bound for the log-square-normalized dyadic twin count, together with a trivial integer nonnegativity fact.
-- child 2 zh: 每个自然数作为整数都大于 -1。
-- child 2 en: Every natural number is greater than -1 as an integer.

theorem Conjectures.Cuts.Cutabf7424b8146345ef17a1e8d
  (h₁ : ∃ (C : ℝ), (0 : ℝ) < C ∧
      (∀ n : ℕ, (0 : ℤ) ≤ (n : ℤ)) ∧
      ∃ (N : ℕ), ∀ (x3 : ℕ), N ≤ x3 →
        C * (x3 : ℝ) / Real.log (x3 : ℝ) ^ (2 : ℕ) ≤
          ↑{x5 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) |
              Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card)
  (h₂ : ∀ n : ℕ, (-1 : ℤ) < (n : ℤ)) :
  (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x5 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  obtain ⟨C, hC, _, hbound⟩ := h₁
  exact ⟨C, hC, hbound⟩
