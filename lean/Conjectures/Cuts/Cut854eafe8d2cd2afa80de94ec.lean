import Mathlib

-- child 1 zh: 小范围 73.2 ≤ x ≤ 10^6 上，加权 von Mangoldt 的 Dirichlet 特征和满足该显式界。
-- child 1 en: On the small range 73.2 <= x <= 10^6 the weighted von Mangoldt character sum obeys the explicit bound.
-- child 2 zh: 大范围 x ≥ 10^6 上同一显式界成立。
-- child 2 en: The same explicit bound holds on x >= 10^6.
theorem Conjectures.Cuts.Cut854eafe8d2cd2afa80de94ec
    (h₁ : ∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (73.2 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (6 : ℕ) → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2))
    (h₂ : ∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2))
    : (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (73.2 : ℝ) ≤ x1 → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) := by
  intro x1 x2 _ x4 hx hq hchi
  by_cases hcut : x1 ≤ (10 : ℝ) ^ (6 : ℕ)
  · exact h₁ x1 x2 x4 hx hcut hq hchi
  · exact h₂ x1 x2 x4 (le_of_lt (lt_of_not_ge hcut)) hq hchi
