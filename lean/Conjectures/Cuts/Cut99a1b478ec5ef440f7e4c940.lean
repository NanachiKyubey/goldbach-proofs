import Mathlib

-- child 1 zh: 同一区间上 psi(x) 减 x 的绝对值上界。
-- child 1 en: The absolute-value bound for psi(x) minus x on the same range.
-- child 2 zh: 绝对值界推出单侧界的一般事实。
-- child 2 en: General fact that an absolute-value bound gives the one-sided bound.

theorem Conjectures.Cuts.Cut99a1b478ec5ef440f7e4c940
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ a b : ℝ, |a| ≤ b → a ≤ b) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hx1 hx2
  exact h₂ _ _ (h₁ x hx1 hx2)
