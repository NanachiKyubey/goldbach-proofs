import Mathlib

-- child 1 zh: 冻结的 psi 单侧上界主体，去掉严格下界条件。
-- child 1 en: The frozen one-sided psi upper bound, without the strict lower-bound conjunct.
-- child 2 zh: 由 10^8 < x1 直接得到的严格下界条件。
-- child 2 en: The strict lower bound 10^8 < x1, which is exactly the first hypothesis.

theorem Conjectures.Cuts.Cutfc35c725b710c6cac4053ae9
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * Real.sqrt x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      (10 : ℝ) ^ (8 : ℕ) < x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * Real.sqrt x1 ∧ (10 : ℝ) ^ (8 : ℕ) < x1) := by
  intro x1 hx1 hx2
  exact ⟨h₁ x1 hx1 hx2, h₂ x1 hx1 hx2⟩
