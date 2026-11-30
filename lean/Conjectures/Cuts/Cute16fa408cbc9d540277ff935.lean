import Mathlib

-- child 1 zh: 冻结的 psi 单侧上界主体，去掉冗余的非负条件。
-- child 1 en: The frozen one-sided psi magnitude bound, without the redundant nonnegativity conjunct.
-- child 2 zh: 由 10^10 <= x1 直接推出的非负条件。
-- child 2 en: Nonnegativity of x1, implied directly by 10^10 <= x1.

theorem Conjectures.Cuts.Cute16fa408cbc9d540277ff935
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * Real.sqrt x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      (0 : ℝ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * Real.sqrt x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 hx1 hx2
  exact ⟨h₁ x1 hx1 hx2, h₂ x1 hx1 hx2⟩
