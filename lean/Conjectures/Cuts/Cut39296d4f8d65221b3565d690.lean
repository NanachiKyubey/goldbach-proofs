import Mathlib

-- premise 1 zh: [10^12, 10^12·√10] 上的 Psi 单侧误差界
-- premise 1 en: the one-sided psi error bound on [10^12, 10^12*sqrt 10]
-- premise 2 zh: [10^12·√10, 10^13] 上的 Psi 单侧误差界
-- premise 2 en: the one-sided psi error bound on [10^12*sqrt 10, 10^13]
theorem Conjectures.Cuts.Cut39296d4f8d65221b3565d690
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) * Real.sqrt (10 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) * Real.sqrt (10 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x1 hx12 hx13
  rcases le_total x1 ((10 : ℝ) ^ (12 : ℕ) * Real.sqrt (10 : ℝ)) with hle | hge
  · exact h1 x1 hx12 hle
  · exact h2 x1 hge hx13
