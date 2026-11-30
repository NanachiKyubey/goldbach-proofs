import Mathlib

/-!
Small range cut: the interval is empty.  The upper bound
`9999999999999999999` is strictly below `10 ^ 19 = 10000000000000000000`,
so the two hypotheses on `x1` are contradictory and the conclusion holds
vacuously.
-/

theorem Conjectures.Cuts.Taskbc8a020b4a04c0801b934fd6 :
    ∀ x1 ≤ (9999999999999999999 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 →
      Real.log x1 ≤ (3000 : ℝ) →
      |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1 := by
  intro x1 hx h10 _hlog
  have h19 : (10 : ℝ) ^ (19 : ℕ) = 10000000000000000000 := by norm_num
  linarith
