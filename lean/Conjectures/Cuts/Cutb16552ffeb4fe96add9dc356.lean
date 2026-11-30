import Mathlib

-- child 1 zh: 在 [10^10, 10^15] 上，ψ(x) − x 的绝对值不超过 0.94 倍平方根。
-- child 1 en: On [10^10, 10^15] the psi error is at most 0.94 sqrt x.
-- child 2 zh: 在 [10^10, 10^15] 上，x 为非负实数。
-- child 2 en: On [10^10, 10^15] the real x is nonnegative.

theorem Conjectures.Cuts.Cutb16552ffeb4fe96add9dc356
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 h1 h2
  exact ⟨h₁ x1 h1 h2, h₂ x1 h1 h2⟩
