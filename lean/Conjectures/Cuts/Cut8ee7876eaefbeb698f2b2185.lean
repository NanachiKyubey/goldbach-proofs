import Mathlib

-- child 1 zh: 该区间上 psi(x) 减 x 的单侧上界。
-- child 1 en: One-sided upper bound for psi(x) minus x on the range.
-- child 2 zh: 该区间上 x 减 psi(x) 的单侧上界。
-- child 2 en: One-sided lower bound for x minus psi(x) on the range.

theorem Conjectures.Cuts.Cut8ee7876eaefbeb698f2b2185
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hx1 hx2
  exact abs_le.mpr ⟨by linarith [h₂ x hx1 hx2], h₁ x hx1 hx2⟩
