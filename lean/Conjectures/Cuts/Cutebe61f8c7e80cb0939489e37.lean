import Mathlib

-- child 1 zh: 零次幂分支：左半窗上的哥猜例外计数（带四次间距约束）被窗口长度线性控制。（标记 4b8ea2e4）
-- child 1 en: Zero log-power branch: the left half window exception count with the quartic gap constraint is controlled linearly by the window length.
-- child 2 zh: 正次幂分支：同一计数在对数幂 k+1 下的估计。（标记 4b8ea2e4）
-- child 2 en: Positive log-power branch: the same count with log-power k+1.

theorem Conjectures.Cuts.Cutebe61f8c7e80cb0939489e37
    (hzero : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ x12.dist (x11 - x12) ^ (4 : ℕ) ≤ x11 ^ (3 : ℕ)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (0 : ℕ)))
    (hpos : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (k : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ x12.dist (x11 - x12) ^ (4 : ℕ) ≤ x11 ^ (3 : ℕ)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (k + 1))) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑{x11 ∈ Finset.Icc (x6 - x7) (x6 - x7 / (2 : ℕ)) | Even x11 ∧ ¬∃ x12 ∈ Finset.range (x11 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime (x11 - x12) ∧ x12.dist (x11 - x12) ^ (4 : ℕ) ≤ x11 ^ (3 : ℕ)}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  intro x1 hx1 x3
  rcases x3 with _ | k
  · exact hzero x1 hx1
  · exact hpos x1 hx1 k
