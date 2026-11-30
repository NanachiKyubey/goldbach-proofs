import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 存在正实数 C，使严格短窗内按 log 平方归一化的孪生素数对数在无界尺度上至少为 C；并附带一个平凡的整数非负性事实。
-- child 1 en: A positive constant C bounds the log-square-normalized strict-window twin count from below on unbounded scales, together with a trivial integer nonnegativity fact.
-- child 2 zh: 每个自然数作为整数都大于 -1。
-- child 2 en: Every natural number is greater than -1 as an integer.

theorem Conjectures.Cuts.Cut906ce2cf1cc7a3ee39d37ea6
  (h₁ : ∃ (C : ℝ), (0 : ℝ) < C ∧
      (∀ n : ℕ, (0 : ℤ) ≤ (n : ℤ)) ∧
      ∀ (N : ℕ), ∃ (X : ℕ), N < X ∧
        C * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) ≤
          ↑{x4 ∈ Finset.range ((2 : ℕ) * X + (1 : ℕ)) |
              X < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * X ∧
                Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card)
  (h₂ : ∀ n : ℕ, (-1 : ℤ) < (n : ℤ)) :
  (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) | x3 < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * x3 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  obtain ⟨C, hC, _, hbound⟩ := h₁
  exact ⟨C, hC, hbound⟩
