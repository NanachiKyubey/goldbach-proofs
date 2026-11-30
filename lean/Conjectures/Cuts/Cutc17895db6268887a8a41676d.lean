import Mathlib

-- child 1 zh: 有限低段 21 到 30 的逐个验证：每个 n 后面 4 以内都有一对相邻素数。
-- child 1 en: Finite low range 21 through 30 checked one by one: for each n a prime pair lies within the next four integers.
-- child 2 zh: 渐近核心段 n ≥ 30 上同样存在相距不超过 4 的相邻素数对。
-- child 2 en: Asymptotic core for n ≥ 30: a prime pair at distance at most four always occurs above n.
--
-- 两个前提按阈值 30 切分定义域，互不蕴含，证明中按 n ≤ 30 分支各用一个。
-- The two premises split the domain at the threshold 30, neither implies the other, and the proof branches on n ≤ 30.

theorem Conjectures.Cuts.Cutc17895db6268887a8a41676d
    (h₁ : ∀ (n : ℕ), (20 : ℕ) < n → n ≤ (30 : ℕ) →
      ∃ (p : ℕ) (q : ℕ), n < p ∧ p < q ∧ q ≤ p + (4 : ℕ) ∧ Nat.Prime p ∧ Nat.Prime q)
    (h₂ : ∀ (n : ℕ), (30 : ℕ) ≤ n →
      ∃ (p : ℕ) (q : ℕ), n < p ∧ p < q ∧ q ≤ p + (4 : ℕ) ∧ Nat.Prime p ∧ Nat.Prime q) :
    (∀ (x1 : ℕ), (20 : ℕ) < x1 → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ x3 < x4 ∧ x4 ≤ x3 + (4 : ℕ) ∧ Nat.Prime x3 ∧ Nat.Prime x4) := by
  intro n hn
  by_cases h : n ≤ (30 : ℕ)
  · exact h₁ n hn h
  · exact h₂ n (by omega)
