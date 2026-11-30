import Mathlib

-- child 1 zh: 在低高度段 log x ≤ 750 上证明同一条 psi 单侧下界。
-- child 1 en: Prove the same one-sided psi lower bound on the low height range log x at most 750.
-- child 2 zh: 在高度段 750 < log x ≤ 1500 上证明同一条 psi 单侧下界。
-- child 2 en: Prove the same one-sided psi lower bound on the height range 750 below log x at most 1500.

theorem Conjectures.Cuts.Cutdc5a9882595aec6cae752403
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (750 : ℝ) →
      -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → (750 : ℝ) < Real.log x1 → Real.log x1 ≤ (1500 : ℝ) →
      -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) →
      -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x hx h1500
  by_cases h : Real.log x ≤ (750 : ℝ)
  · exact h₁ x hx h
  · exact h₂ x hx (lt_of_not_ge h) h1500
