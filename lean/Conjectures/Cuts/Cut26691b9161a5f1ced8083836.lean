import Mathlib

-- child 1 zh: 在闭区间 5 倍的 10 的 9 次幂到 10 的 10 次幂上，psi 误差不超过 0.94 乘根号 x。
-- child 1 en: psi error at most 0.94 sqrt x on the closed interval from 5 times 10 to the 9 up to 10 to the 10.
-- child 2 zh: 在同一区间上 x 非负。
-- child 2 en: nonnegativity of x on the same interval.

theorem Conjectures.Cuts.Cut26691b9161a5f1ced8083836
    (h₁ : ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 →
      x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 →
      x1 ≤ (10 : ℝ) ^ (10 : ℕ) → (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x1 →
      x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 hx1 hx2
  exact ⟨h₁ x1 hx1 hx2, h₂ x1 hx1 hx2⟩
