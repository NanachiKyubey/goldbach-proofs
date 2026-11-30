import Mathlib

-- child 1 zh: 上侧半支：psi(x) 减 x 不超过右侧给出的界。
-- child 1 en: Upper half: psi(x) minus x is at most the stated bound.
-- child 2 zh: 下侧半支：psi(x) 减 x 不小于所给界的相反数。
-- child 2 en: Lower half: psi(x) minus x is at least minus the stated bound.
-- Two independent directions of one two-sided estimate; their conjunction is the parent.

theorem Conjectures.Cuts.Cute53df71ddaad42dbb9f70022
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx1 hx2
  exact abs_le.mpr ⟨h₂ x1 hx1 hx2, h₁ x1 hx1 hx2⟩
