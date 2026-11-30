import Mathlib

-- premise 1 zh: 下半段 [10^13, 10^14] 上的 Psi 误差界
-- premise 1 en: the bound on the lower range [10^13, 10^14]
-- premise 2 zh: 上半段 [10^14, 10^15] 上的 Psi 误差界
-- premise 2 en: the bound on the upper range [10^14, 10^15]
theorem Conjectures.Cuts.Cut3e0fd5f3d3ade9fa91c279b0
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    : (∀ (x1 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hx13 hx15
  rcases le_total x1 ((10 : ℝ) ^ (14 : ℕ)) with hle | hge
  · exact h1 x1 hx13 hle
  · exact h2 x1 hge hx15
