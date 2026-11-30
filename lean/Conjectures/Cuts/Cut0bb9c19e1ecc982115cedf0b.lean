import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- 拆题角度：把严格短窗的计数下界与权重的代数归一化分离。
-- child 1 zh: 核心解析下界。存在正常数 c 与阈值 N，使所有 x3 至少为 N 时，c 倍的 x3 除以对数的平方不超过严格短窗内孪生素数对数目（此前提为分解式权重，即 c 先乘括号内的归一化量）。
-- child 1 en: The analytic core. Some positive c and threshold N make c times the normalized weight x3 over squared log at most the twin-pair count in the strict short window, for every x3 at least N (the weight here is the factored form, c multiplying the bracketed normalization).
-- child 2 zh: 权重归一化的常数缩减。对每个正数 c 与每个 x3，把 c 减半后仍不超过 c 倍的同一归一化量；这一步只用到 x3 非负与对数平方非负，把分解式权重换成冻结命题里先乘后除的写法。
-- child 2 en: Constant shrinking for the normalized weight. For every positive c and every x3, halving c still stays below c times the same normalized quantity; only nonnegativity of x3 and of the squared log is used, converting the factored weight into the multiply-then-divide shape of the frozen statement.

theorem Conjectures.Cuts.Cut0bb9c19e1ecc982115cedf0b
    (h₁ : ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (N : ℕ), ∀ (x3 : ℕ), N ≤ x3 →
      c * (↑x3 / Real.log ↑x3 ^ (2 : ℕ)) ≤
        ↑{x5 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) | x3 < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * x3 ∧ Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card)
    (h₂ : ∀ (x3 : ℕ) (c : ℝ), (0 : ℝ) < c →
      c / (2 : ℝ) * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ c * (↑x3 / Real.log ↑x3 ^ (2 : ℕ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x5 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) | x3 < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * x3 ∧ Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  obtain ⟨c, hc, N, hN⟩ := h₁
  refine ⟨c / 2, div_pos hc (by norm_num), N, ?_⟩
  intro x3 hx3
  exact le_trans (h₂ x3 c hc) (hN x3 hx3)
