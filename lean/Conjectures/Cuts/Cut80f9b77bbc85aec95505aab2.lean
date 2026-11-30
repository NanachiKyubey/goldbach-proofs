import Mathlib

-- child 1 zh: 上半侧，psi x1 - x1 不超过 875e-9 乘 x1 除以 log x1。
-- child 2 zh: 下半侧，x1 - psi x1 不超过同一阈值。

theorem Conjectures.Cuts.Cut80f9b77bbc85aec95505aab2
    (h₁ : (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → (Chebyshev.psi x1 - x1) ≤ 875e-9 * x1 / Real.log x1))
    (h₂ : (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → (-(Chebyshev.psi x1 - x1)) ≤ 875e-9 * x1 / Real.log x1)) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  intro x1 h1 h2
  have hA := h₁ x1 h1 h2
  have hC := h₂ x1 h1 h2
  exact abs_le.mpr ⟨by linarith, hA⟩
