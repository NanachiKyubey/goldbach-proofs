import Mathlib

theorem Conjectures.Cuts.Cut3664ea656522a9b5b845555f
    -- child 1 zh: 零次幂分支：左半窗 (X−H, X−H/2] 上的哥猜例外计数被窗口长度线性控制。（标记 8d7b0b0e）
    -- child 1 en: Zero log-power branch: on the left half window the Goldbach exception count is controlled linearly by the window length.
    (hzero : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (0 : ℕ))
    -- child 2 zh: 正次幂分支：同一左半窗计数在对数幂 k+1 下的估计。（标记 8d7b0b0e）
    -- child 2 en: Positive log-power branch: the same left half window count with log-power k+1.
    (hpos : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (k : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (k + 1)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((1 / 18 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro x1 hx1 x3
  rcases x3 with _ | k
  · exact hzero x1 hx1
  · exact hpos x1 hx1 k
