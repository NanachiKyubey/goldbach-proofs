import Mathlib

-- child 1 zh: 在开区间 10 的 9 次幂到 5 倍的 10 的 9 次幂上，psi 误差不超过 0.94 乘根号 x。
-- child 1 en: psi error at most 0.94 sqrt x on the open interval from 10 to the 9 to 5 times 10 to the 9.
-- child 2 zh: 在同一区间上 x 非负。
-- child 2 en: nonnegativity of x on the same interval.

theorem Conjectures.Cuts.Cut05cfac67290f2de57deecd1d
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 hx1 hx2
  exact ⟨h₁ x1 hx1 hx2, h₂ x1 hx1 hx2⟩
