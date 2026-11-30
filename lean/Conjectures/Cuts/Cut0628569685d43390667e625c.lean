import Mathlib

-- child 1 zh: 在 (10^8, 5·10^8] 上，ψ(x) − x 不超过 0.94 倍平方根。
-- child 1 en: On (10^8, 5*10^8] the psi error is at most 0.94 sqrt x.
-- child 2 zh: 在 (10^8, 5·10^8] 上，x 为非负实数。
-- child 2 en: On (10^8, 5*10^8] the real x is nonnegative.

theorem Conjectures.Cuts.Cut0628569685d43390667e625c
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → (0 : ℝ) ≤ x1 → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 h1 h2 _
  exact ⟨h₁ x1 h1 h2, h₂ x1 h1 h2⟩
