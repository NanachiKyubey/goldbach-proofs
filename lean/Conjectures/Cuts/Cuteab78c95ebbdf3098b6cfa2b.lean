import Mathlib.NumberTheory.Chebyshev

theorem Conjectures.Cuts.Cuteab78c95ebbdf3098b6cfa2b
    (h₁ : ∀ (x1 : ℝ), Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → x1 - Chebyshev.psi x1 < 193378e-13 * x1)
    (h₂ : ∀ (x1 : ℝ), Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → x1 - Chebyshev.psi x1 < 109073e-13 * x1)
    (h₃ : ∀ (x1 : ℝ), Real.exp (50 : ℝ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) → x1 - Chebyshev.psi x1 < 111990e-14 * x1)
    (h₄ : ∀ (x1 : ℝ), Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (2500 : ℝ) → x1 - Chebyshev.psi x1 < 245299e-17 * x1) :
    ∀ (x1 : ℝ), (Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → x1 - Chebyshev.psi x1 < 193378e-13 * x1) ∧ (Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → x1 - Chebyshev.psi x1 < 109073e-13 * x1) ∧ (Real.exp (50 : ℝ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) → x1 - Chebyshev.psi x1 < 111990e-14 * x1) ∧ (Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (2500 : ℝ) → x1 - Chebyshev.psi x1 < 245299e-17 * x1) := by
  intro x1
  exact ⟨h₁ x1, h₂ x1, h₃ x1, h₄ x1⟩
