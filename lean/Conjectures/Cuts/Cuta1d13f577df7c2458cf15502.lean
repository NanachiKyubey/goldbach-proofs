import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real


-- child 1 zh: Chebyshev ψ 的双侧平方根误差界，1,000,000 ≤ x ≤ 1,018,504。
-- child 1 en: Two-sided square-root error for Chebyshev ψ from 1,000,000 through 1,018,504.
-- child 2 zh: Chebyshev ψ 的双侧平方根误差界，1,018,504 ≤ x ≤ 34,000,000。
-- child 2 en: Two-sided square-root error for Chebyshev ψ from 1,018,504 through 34,000,000.
-- child 3 zh: Chebyshev ψ 的双侧平方根误差界，34,000,000 ≤ x ≤ 67,000,000。
-- child 3 en: Two-sided square-root error for Chebyshev ψ from 34,000,000 through 67,000,000.
-- child 4 zh: Chebyshev ψ 的双侧平方根误差界，67,000,000 ≤ x ≤ 100,000,000。
-- child 4 en: Two-sided square-root error for Chebyshev ψ from 67,000,000 through 100,000,000.

theorem Conjectures.Cuts.Cuta1d13f577df7c2458cf15502
    (h₁ : ∀ x : ℝ, (10 : ℝ) ^ (6 : ℕ) ≤ x → x ≤ 1018504 →
      |Chebyshev.psi x-x| ≤ (0.94 : ℝ)*Real.sqrt x)
    (h₂ : ∀ x : ℝ, 1018504 ≤ x → x ≤ 34000000 →
      |Chebyshev.psi x-x| ≤ (0.94 : ℝ)*Real.sqrt x)
    (h₃ : ∀ x : ℝ, 34000000 ≤ x → x ≤ 67000000 →
      |Chebyshev.psi x-x| ≤ (0.94 : ℝ)*Real.sqrt x)
    (h₄ : ∀ x : ℝ, 67000000 ≤ x → x ≤ (10 : ℝ) ^ (8 : ℕ) →
      |Chebyshev.psi x-x| ≤ (0.94 : ℝ)*Real.sqrt x) : (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 ∧ (10 : ℝ) ^ (6 : ℕ) ≤ x1) := by
  intro x hlo hhi
  refine ⟨?_, hlo⟩
  rcases le_or_gt x 1018504 with hx | hx
  · exact h₁ x hlo hx
  · rcases le_or_gt x 34000000 with hy | hy
    · exact h₂ x hx.le hy
    · rcases le_or_gt x 67000000 with hz | hz
      · exact h₃ x hy.le hz
      · exact h₄ x hz.le hhi
