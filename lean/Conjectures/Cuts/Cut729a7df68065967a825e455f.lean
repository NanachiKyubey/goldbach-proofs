import Mathlib

-- child 1 zh: e^40 到 e^45 段的 psi 上差单侧界。
-- child 2 zh: e^45 到 e^50 段的同一上差界。
-- child 3 zh: e^50 到 e^100 段的同一上差界。
-- child 4 zh: e^100 到 e^2500 段的同一上差界。

theorem Conjectures.Cuts.Cut729a7df68065967a825e455f
    (h₁ : (∀ (x1 : ℝ), Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → Chebyshev.psi x1 - x1 < 193378e-13 * x1))
    (h₂ : (∀ (x1 : ℝ), Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → Chebyshev.psi x1 - x1 < 109073e-13 * x1))
    (h₃ : (∀ (x1 : ℝ), Real.exp (50 : ℝ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) → Chebyshev.psi x1 - x1 < 111990e-14 * x1))
    (h₄ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (2500 : ℝ) → Chebyshev.psi x1 - x1 < 245299e-17 * x1)) :
    (∀ (x1 : ℝ), (Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → Chebyshev.psi x1 - x1 < 193378e-13 * x1) ∧ (Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → Chebyshev.psi x1 - x1 < 109073e-13 * x1) ∧ (Real.exp (50 : ℝ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) → Chebyshev.psi x1 - x1 < 111990e-14 * x1) ∧ (Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (2500 : ℝ) → Chebyshev.psi x1 - x1 < 245299e-17 * x1)) := by
  intro x1
  exact ⟨h₁ x1, h₂ x1, h₃ x1, h₄ x1⟩
