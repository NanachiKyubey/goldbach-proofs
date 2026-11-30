import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 99999999999999 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 99999999999999, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 99999999999999 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 99999999999999, the remaining conditions hold.

theorem Conjectures.Cuts.Cut1472355624bee8a2ad3cced3
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (99999999999999 : ℝ) → (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (99999999999999 : ℝ) < x1 → (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1
  by_cases hB : x1 ≤ (99999999999999 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)
