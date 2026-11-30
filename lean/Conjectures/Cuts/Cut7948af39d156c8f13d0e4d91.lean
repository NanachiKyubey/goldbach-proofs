import Mathlib

-- premise 1 zh: [exp 40, exp 42] 上的 Psi 单侧误差界
-- premise 1 en: the one-sided error bound on [exp 40, exp 42]
-- premise 2 zh: [exp 42, exp 45] 上的 Psi 单侧误差界
-- premise 2 en: the one-sided error bound on [exp 42, exp 45]
theorem Conjectures.Cuts.Cut7948af39d156c8f13d0e4d91
    (h1 : ∀ (x1 : ℝ), Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (42 : ℝ) → x1 - Chebyshev.psi x1 < 193378e-13 * x1)
    (h2 : ∀ (x1 : ℝ), Real.exp (42 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → x1 - Chebyshev.psi x1 < 193378e-13 * x1)
    : (∀ (x1 : ℝ), Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → x1 - Chebyshev.psi x1 < 193378e-13 * x1) := by
  intro x1 hx40 hx45
  rcases le_total x1 (Real.exp (42 : ℝ)) with hle | hge
  · exact h1 x1 hx40 hle
  · exact h2 x1 hge hx45
