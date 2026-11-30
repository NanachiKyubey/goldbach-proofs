import Mathlib

-- premise 1 zh：第一条带：指数区间 e^40 到 e^45 上的 Psi 误差
-- premise 1 en: the first band, psi error on e^40 to e^45
-- premise 2 zh：第二条带：指数区间 e^45 到 e^50 上的 Psi 误差
-- premise 2 en: the second band, psi error on e^45 to e^50
-- premise 3 zh：第三条带：指数区间 e^50 到 e^100 上的 Psi 误差
-- premise 3 en: the third band, psi error on e^50 to e^100
-- premise 4 zh：第四条带：指数区间 e^100 到 e^2500 上的 Psi 误差
-- premise 4 en: the fourth band, psi error on e^100 to e^2500
theorem Conjectures.Cuts.Cut6795277688423eaf9a73fe9a
    (h1 : ∀ (x1 : ℝ), (Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → x1 - Chebyshev.psi x1 < 193378e-13 * x1))
    (h2 : ∀ (x1 : ℝ), (Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → x1 - Chebyshev.psi x1 < 109073e-13 * x1))
    (h3 : ∀ (x1 : ℝ), (Real.exp (50 : ℝ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) → x1 - Chebyshev.psi x1 < 111990e-14 * x1))
    (h4 : ∀ (x1 : ℝ), (Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (2500 : ℝ) → x1 - Chebyshev.psi x1 < 245299e-17 * x1))
    : (∀ (x1 : ℝ), (Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → x1 - Chebyshev.psi x1 < 193378e-13 * x1) ∧ (Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → x1 - Chebyshev.psi x1 < 109073e-13 * x1) ∧ (Real.exp (50 : ℝ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) → x1 - Chebyshev.psi x1 < 111990e-14 * x1) ∧ (Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (2500 : ℝ) → x1 - Chebyshev.psi x1 < 245299e-17 * x1)) := by
  intro x1
  exact ⟨h1 x1, h2 x1, h3 x1, h4 x1⟩
