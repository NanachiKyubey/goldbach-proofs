import Mathlib
import Conjectures.JoshiAbc.HeightBridge

theorem Conjectures.Cuts.Task7bf19398f1569265872c102c : (∀ (x1 : ℕ), (0 : ℕ) < x1 → Real.log ↑(x1 ^ (2 : ℕ)) = (2 : ℝ) * Real.log ↑x1) := by
  intro x1 hx
  simp [Nat.cast_pow, Real.log_pow]
