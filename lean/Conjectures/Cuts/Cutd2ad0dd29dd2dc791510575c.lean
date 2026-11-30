import Mathlib

-- child 1 zh: 零次幂分支：对任意正实数 x1，存在正实数 x4 与自然数 x5，使短窗内哥猜例外偶数计数不超过 x4 · x7 / (1 + log x6)^0。（标记 6a1c1232）
-- child 1 en: Zeroth-power branch: for each positive real x1 there are x4 > 0 and x5 so that the exceptional even count in the short window is at most x4 * x7 / (1 + log x6)^0.
-- child 2 zh: 正次幂分支：对任意正实数 x1 与自然数 k，存在正实数 x4 与自然数 x5，使同一计数不超过 x4 · x7 / (1 + log x6)^(k+1)。（标记 6a1c1232）
-- child 2 en: Positive-power branch: for each positive real x1 and each natural k there are x4 > 0 and x5 with the same count at most x4 * x7 / (1 + log x6)^(k+1).

theorem Conjectures.Cuts.Cutd2ad0dd29dd2dc791510575c
    (hzero : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (0 : ℕ))
    (hpos : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (k : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (k + 1)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) < (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13)}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro x1 hx1 x3
  rcases x3 with _ | k
  · exact hzero x1 hx1
  · exact hpos x1 hx1 k
