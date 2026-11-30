import Mathlib

theorem Conjectures.Cuts.Taskc52047f80f8378ee8ec3a157 :
    ∀ (x1 : ℕ) (x2 : ℤ), x2 = ↑x1 + (2 : ℤ) ∨ x2 = ↑x1 ∨ x2 = ↑x1 - (2 : ℤ) → |x2 - ↑x1| ≤ (2 : ℤ) := by
  intro x1 x2 h
  rcases h with h | h | h <;> rw [h] <;> norm_num
