import Mathlib

-- child 1 zh: 冻结界在上段 10^6 < x1 上的扭曲 von Mangoldt 和估计。
-- child 1 en: Twisted von Mangoldt bound restricted to the upper slice 10^6 < x1.
-- child 2 zh: 同一冻结界在下段 x1 ≤ 10^6 上的扭曲 von Mangoldt 和估计。
-- child 2 en: Same bound restricted to the lower slice x1 ≤ 10^6.
theorem Conjectures.Cuts.Cut9a8a71764f5021a954512253
    (h₁ : ∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), 73.2 ≤ x1 → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → (10 : ℝ) ^ (6 : ℕ) < x1 → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2))
    (h₂ : ∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), 73.2 ≤ x1 → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → x1 ≤ (10 : ℝ) ^ (6 : ℕ) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) : (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), 73.2 ≤ x1 → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) := by
  exact fun x1 x2 x3 x4 hx73 hx3 hxne =>
    if hle : x1 ≤ (10 : ℝ) ^ (6 : ℕ) then
      @h₂ x1 x2 x3 x4 hx73 hx3 hxne hle
    else
      @h₁ x1 x2 x3 x4 hx73 hx3 hxne (lt_of_not_ge hle)
