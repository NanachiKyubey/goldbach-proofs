import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Tasked9b3cc8fc7f8bbdc252905a : (∀ x1 ≤ (999999 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x hUpper hLower _
  have hImpossible : (10 : ℝ) ^ (6 : ℕ) ≤ 999999 := hLower.trans hUpper
  norm_num at hImpossible
