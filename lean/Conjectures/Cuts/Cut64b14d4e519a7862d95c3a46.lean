import Mathlib

-- child 1 zh: 上侧误差：在 [10^10, 10^13] 上 psi x - x 不超过 0.94 sqrt(x)。
-- child 1 en: Upper error: psi x - x is at most 0.94 sqrt(x) on [10^10, 10^13].
-- child 2 zh: 下侧误差：在 [10^10, 10^13] 上 x - psi x 不超过 0.94 sqrt(x)。
-- child 2 en: Lower error: x - psi x is at most 0.94 sqrt(x) on [10^10, 10^13].

theorem Conjectures.Cuts.Cut64b14d4e519a7862d95c3a46
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hlow hhigh
  have hup := h₁ x1 hlow hhigh
  have hdown := h₂ x1 hlow hhigh
  rw [abs_le]
  constructor <;> linarith
