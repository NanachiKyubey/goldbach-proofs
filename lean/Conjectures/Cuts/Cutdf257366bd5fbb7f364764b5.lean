import Mathlib

-- child 1 zh: 冻结命题的常数减半版本：扭曲 von Mangoldt 和的范数不超过右端的一半。
-- child 1 en: The frozen twisted von Mangoldt bound with the right-hand side halved.
-- child 2 zh: 若 a 非负且 a ≤ b/2，则 a ≤ b（初等算术事实）。
-- child 2 en: For nonnegative a, a ≤ b/2 implies a ≤ b (elementary arithmetic).
-- 组合方式：半常数上界 + 范数非负 ⇒ 冻结命题。

theorem Conjectures.Cuts.Cutdf257366bd5fbb7f364764b5
    (h₁ : (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), 73.2 ≤ x1 → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ (1 / 2 : ℝ) * (√x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2))))
    (h₂ : ∀ (a b : ℝ), 0 ≤ a → a ≤ (1 / 2 : ℝ) * b → a ≤ b) :
    (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), 73.2 ≤ x1 → (3 : ℕ) ≤ x2 → x4 ≠ (1 : DirichletCharacter ℂ x2) → ‖∑ x8 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊, ↑(ArithmeticFunction.vonMangoldt x8) * x4 ↑x8‖ ≤ √x1 * (Real.log x1 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x2 * Real.log x1 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x1 + (1 / 2 : ℝ) * Real.log ↑x2)) := by
  intro x1 x2 x3 x4 hx1 hx2 hx4
  exact h₂ _ _ (norm_nonneg _) (h₁ x1 x2 x4 hx1 hx2 hx4)
