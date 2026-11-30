import Mathlib

-- The frozen absolute-value error bound is split into its two one-sided halves on the
-- identical interval: the upper one-sided bound and the lower one-sided bound. Each half
-- is a separate analytic input, and abs_le recombines them into the frozen statement.
-- child 1 zh: 上侧单侧界：同一区间上的单侧上界。
-- child 1 en: Upper one-sided bound on the identical interval.
-- child 2 zh: 下侧单侧界：同一区间上的单侧下界。
-- child 2 en: Lower one-sided bound on the identical interval.

theorem Conjectures.Cuts.Cut62047a9a9bc22ac007b78099
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → -(Chebyshev.psi x1 - x1) ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx1 hx2
  have h1 := h₁ x1 hx1 hx2
  have h2 := h₂ x1 hx1 hx2
  rw [abs_le]
  exact ⟨by linarith, h1⟩
