import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Conjectures.Cuts.Task62a7d6af88024a3646d5edd4

theorem Conjectures.Cuts.Taskffbcf027af838c0e7f50ad0c :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x hx1 hx2
  exact ⟨Conjectures.Cuts.Task62a7d6af88024a3646d5edd4 x (le_of_lt hx1) hx2,
    le_trans (by norm_num) (le_of_lt hx1)⟩
