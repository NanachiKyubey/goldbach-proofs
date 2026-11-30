import Mathlib

-- child 1 zh: 上侧单边界：在 10 的 11 次方到 5 乘 10 的 11 次方之间，冯·曼戈尔特函数的部分和减去 x1 至多为 0.94 乘以 x1 的平方根。
-- child 1 en: Upper one-sided bound: for x1 from 10 to the eleventh up to 5 times 10 to the eleventh, the sum of the von Mangoldt function minus x1 is at most 0.94 times the square root of x1.
-- child 2 zh: 下侧单边界：同一区间上，x1 减去冯·曼戈尔特函数的部分和至多为 0.94 乘以 x1 的平方根。
-- child 2 en: Lower one-sided bound: on the same range, x1 minus the sum of the von Mangoldt function is at most 0.94 times the square root of x1.

theorem Conjectures.Cuts.Cut6d42d1549c799d8270b885b5
    (h₁ : ∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) → ∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1 ≤ (94 / 100 : ℝ) * √↑x1)
    (h₂ : ∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) → ↑x1 - ∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 ≤ (94 / 100 : ℝ) * √↑x1)
    : (∀ (x1 : ℕ), (10 : ℕ) ^ (11 : ℕ) ≤ x1 → x1 ≤ (500000000000 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1) := by
  intro x1 hlo hhi
  have b1 := h₁ x1 hlo hhi
  have b2 := h₂ x1 hlo hhi
  exact abs_le.mpr ⟨by linarith, b1⟩
