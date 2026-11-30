import Mathlib

-- premise 1 zh: 拆题的第一半区间
-- premise 1 en: first half of the split interval
-- premise 2 zh: 拆题的第二半区间
-- premise 2 en: second half of the split interval
theorem Conjectures.Cuts.Cutdd21abd900f36c0e99506985
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (16 : ℕ) ≤ x1 → x1 ≤ Real.sqrt (((10 : ℝ) ^ (16 : ℕ)) * ((10 : ℝ) ^ (19 : ℕ))) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), Real.sqrt (((10 : ℝ) ^ (16 : ℕ)) * ((10 : ℝ) ^ (19 : ℕ))) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (16 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  rcases le_total x1 (Real.sqrt (((10 : ℝ) ^ (16 : ℕ)) * ((10 : ℝ) ^ (19 : ℕ)))) with hle | hge
  · exact h1 x1 hlo hle
  · exact h2 x1 hge hhi
