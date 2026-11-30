import Mathlib

-- premise 1 zh: 拆题的第一半区间
-- premise 1 en: first half of the split interval
-- premise 2 zh: 拆题的第二半区间
-- premise 2 en: second half of the split interval
theorem Conjectures.Cuts.Cuta9b6ab277caad110acb9f98f
    (h1 : ∀ (x1 : ℝ), Real.exp (2500 : ℝ) ≤ x1 → x1 ≤ Real.sqrt ((Real.exp (2500 : ℝ)) * (Real.exp (3000 : ℝ))) → x1 - Chebyshev.psi x1 < 906304e-18 * x1)
    (h2 : ∀ (x1 : ℝ), Real.sqrt ((Real.exp (2500 : ℝ)) * (Real.exp (3000 : ℝ))) ≤ x1 → x1 ≤ Real.exp (3000 : ℝ) → x1 - Chebyshev.psi x1 < 906304e-18 * x1)
    : (∀ (x1 : ℝ), Real.exp (2500 : ℝ) ≤ x1 → x1 ≤ Real.exp (3000 : ℝ) → x1 - Chebyshev.psi x1 < 906304e-18 * x1) := by
  intro x1 hlo hhi
  rcases le_total x1 (Real.sqrt ((Real.exp (2500 : ℝ)) * (Real.exp (3000 : ℝ)))) with hle | hge
  · exact h1 x1 hlo hle
  · exact h2 x1 hge hhi
