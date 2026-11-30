import Mathlib

-- child 1 zh: 情形 x3 等于零：此时对数节省项消失，窗口内偶数个数的上界退化为窗长本身，目标成为普通计数界。
-- child 1 en: Case x3 equals zero: the logarithmic saving disappears, the bound on the number of even integers in the window degenerates to the window length, so the goal becomes a plain counting bound.
-- child 2 zh: 情形 x3 至少为一：保留对数节省项的主体情形。
-- child 2 en: Case x3 at least one: the substantive case that keeps the logarithmic saving.

theorem Conjectures.Cuts.Cut39bf7dec142c0a7e81a87975
  (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), x3 = (0 : ℕ) → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) ≤ √(↑x6 : ℝ) → (↑{x12 : ℕ | x12 ∈ Finset.Icc (x6 - x7) x6 ∧ Even x12 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ Nat.Prime (x14 + (6 : ℕ)) ∧ x13 + x14 = x12}.ncard : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3)
  (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), (1 : ℕ) ≤ x3 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) ≤ √(↑x6 : ℝ) → (↑{x12 : ℕ | x12 ∈ Finset.Icc (x6 - x7) x6 ∧ Even x12 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ Nat.Prime (x14 + (6 : ℕ)) ∧ x13 + x14 = x12}.ncard : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3)
  : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) ≤ √(↑x6 : ℝ) → (↑{x12 : ℕ | x12 ∈ Finset.Icc (x6 - x7) x6 ∧ Even x12 ∧ ¬∃ (x13 : ℕ) (x14 : ℕ), Nat.Prime x13 ∧ Nat.Prime x14 ∧ Nat.Prime (x14 + (6 : ℕ)) ∧ x13 + x14 = x12}.ncard : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3 := by
  intro x1 h1 x3
  by_cases hc : x3 = 0
  · exact h₁ x1 h1 x3 hc
  · exact h₂ x1 h1 x3 (Nat.one_le_iff_ne_zero.mpr hc)
