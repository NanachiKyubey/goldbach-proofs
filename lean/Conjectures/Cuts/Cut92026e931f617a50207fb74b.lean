import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 2 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 2, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 2 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 2, the remaining conditions hold.

theorem Conjectures.Cuts.Cut92026e931f617a50207fb74b
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (2 : ℝ) → (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (2 : ℝ) < x1 → (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) :
    (∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → -(9e-7 * x1 / Real.log x1) ≤ Chebyshev.theta x1 - x1) := by
  intro x1
  by_cases hB : x1 ≤ (2 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)
