import Mathlib.NumberTheory.Chebyshev

-- child 1 zh: 区间 [10^14, 5*10^14] 上的 Chebyshev psi 显式误差界
-- child 1 en: explicit Chebyshev psi error bound on [10^14, 5*10^14]
-- child 2 zh: 区间 [5*10^14, 10^15] 上的 Chebyshev psi 显式误差界
-- child 2 en: explicit Chebyshev psi error bound on [5*10^14, 10^15]

theorem Conjectures.Cuts.Cut67c529b9ed2c591a523231af
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (500000000000000 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (500000000000000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x hA hB
  rcases le_total x (500000000000000 : ℝ) with hx | hx
  · exact h₁ x hA hx
  · exact h₂ x hx hB
