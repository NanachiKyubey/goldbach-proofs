import Mathlib

-- child 1 zh: 冻结的 psi 单侧下界主体，去掉下界条件。
-- child 1 en: The frozen one-sided psi lower bound, without the lower-bound conjunct.
-- child 2 zh: 由 10^10 <= x1 直接得到的下界条件。
-- child 2 en: The lower bound 10^10 <= x1, which is exactly the first hypothesis.

theorem Conjectures.Cuts.Cut5eca33197c6c08d865c33767
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      -(0.94 * Real.sqrt x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      (10 : ℝ) ^ (10 : ℕ) ≤ x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      -(0.94 * Real.sqrt x1) ≤ Chebyshev.psi x1 - x1 ∧ (10 : ℝ) ^ (10 : ℕ) ≤ x1) := by
  intro x1 hx1 hx2
  exact ⟨h₁ x1 hx1 hx2, h₂ x1 hx1 hx2⟩
