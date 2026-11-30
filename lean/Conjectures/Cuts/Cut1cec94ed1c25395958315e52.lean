import Mathlib

-- premise 1 zh: 拆题的第一半区间
-- premise 1 en: first half of the split interval
-- premise 2 zh: 拆题的第二半区间
-- premise 2 en: second half of the split interval
theorem Conjectures.Cuts.Cut1cec94ed1c25395958315e52
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ Real.sqrt (((10 : ℝ) ^ (8 : ℕ)) * ((10 : ℝ) ^ (9 : ℕ))) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    (h2 : ∀ (x1 : ℝ), Real.sqrt (((10 : ℝ) ^ (8 : ℕ)) * ((10 : ℝ) ^ (9 : ℕ))) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1) := by
  intro x1 hlo hhi
  rcases le_total x1 (Real.sqrt (((10 : ℝ) ^ (8 : ℕ)) * ((10 : ℝ) ^ (9 : ℕ)))) with hle | hge
  · exact h1 x1 hlo hle
  · exact h2 x1 hge hhi
