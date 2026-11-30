import Mathlib
import Conjectures.JoshiAbc.HeightBridge

theorem Conjectures.Cuts.Taskc51b9e645cd05cf60084ab53 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), Real.log ↑x3 ≤ ((1 : ℝ) + x1) * Real.log ↑x3) := by
  intro x1 hx1 x3
  have h : (0 : ℝ) ≤ Real.log ↑x3 := Real.log_natCast_nonneg x3
  nlinarith [hx1, h]
