import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 9999999999999999999 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 9999999999999999999, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 9999999999999999999 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 9999999999999999999, the remaining conditions hold.

theorem Conjectures.Cuts.Cut43a444e1774216f862c1636d
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (9999999999999999999 : ℝ) → (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (9999999999999999999 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (3000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1
  by_cases hB : x1 ≤ (9999999999999999999 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)
