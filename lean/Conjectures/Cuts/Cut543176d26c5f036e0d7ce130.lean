import Mathlib

-- child 1 zh: 零次幂分支：左半窗中缺失 q、q+6 素数对的偶数个数被窗口长度线性控制。（标记 b32c1d27）
-- child 1 en: Zero log-power branch: the count of even targets missing the q, q+6 prime pair is controlled linearly by the window length.
-- child 2 zh: 正次幂分支：同一计数在对数幂 k+1 下的估计。（标记 b32c1d27）
-- child 2 en: Positive log-power branch: the same count with log-power k+1.

theorem Conjectures.Cuts.Cut543176d26c5f036e0d7ce130
    (hzero : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ Nat.Prime (x11 - x12 + (6 : ℕ))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (0 : ℕ)))
    (hpos : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (k : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ Nat.Prime (x11 - x12 + (6 : ℕ))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (k + 1))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ Nat.Prime (x11 - x12 + (6 : ℕ))}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro x1 hx1 x3
  rcases x3 with _ | k
  · exact hzero x1 hx1
  · exact hpos x1 hx1 k
