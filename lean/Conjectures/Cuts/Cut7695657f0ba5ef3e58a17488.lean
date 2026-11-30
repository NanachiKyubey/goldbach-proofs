import Mathlib

-- child 1 zh: 前段区间：对任意切点 X 与 10^12 ≤ x < X 的全部 x，整体 ψ 误差绝对值不超过 x/(10080·log x)。
-- child 1 en: The lower range: for any cut point X and every x with 10^12 ≤ x < X, the absolute overall psi error stays within x/(10080·log x).
-- child 2 zh: 后段区间：存在起点 X₀，使每个 X₀ ≤ x 的整体 ψ 误差绝对值不超过 x/(10080·log x)。
-- child 2 en: The upper range: some origin X₀ makes the absolute overall psi error stay within x/(10080·log x) for every x at or above X₀.
theorem Conjectures.Cuts.Cut7695657f0ba5ef3e58a17488
    (lower :
      ∀ (X : ℕ), ∀ (x : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x → x < X →
        |∑ x3 ∈ Finset.range (x + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 - ↑x| ≤ ↑x / ((10080 : ℝ) * Real.log ↑x))
    (upper :
      ∃ (X : ℕ), ∀ (x : ℕ), X ≤ x →
        |∑ x3 ∈ Finset.range (x + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 - ↑x| ≤ ↑x / ((10080 : ℝ) * Real.log ↑x)) :
    (∀ (x1 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x1 → |∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x3 - ↑x1| ≤ ↑x1 / ((10080 : ℝ) * Real.log ↑x1)) := by
  obtain ⟨X₂, h₂⟩ := upper
  intro x hx
  by_cases hlt : x < X₂
  · exact lower X₂ x hx hlt
  · exact h₂ x (Nat.le_of_not_lt hlt)
