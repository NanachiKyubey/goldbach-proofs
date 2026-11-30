import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 小范围：对每个不超过 999999 的 x1，结论的其余条件成立。
-- child 1 en: Small range: for every x1 at most 999999, the remaining conditions hold.
-- child 2 zh: 大范围：对每个大于 999999 的 x1，结论的其余条件成立。
-- child 2 en: Large range: for every x1 above 999999, the remaining conditions hold.

theorem Conjectures.Cuts.Cut9faf25b7a839721f5b2afef9
    (h₁ : ∀ (x1 : ℝ), x1 ≤ (999999 : ℝ) → (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1)
    (h₂ : ∀ (x1 : ℝ), (999999 : ℝ) < x1 → (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1
  by_cases hB : x1 ≤ (999999 : ℝ)
  · exact h₁ x1 hB
  · exact h₂ x1 (by linarith)
