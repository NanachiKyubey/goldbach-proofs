import Mathlib

theorem Conjectures.Cuts.Task7367f70493743f82ed2253d8 :
    (∀ (x1 : ℕ), (16384 : ℕ) ≤ x1 → (0 : ℝ) ≤ Real.log ↑x1 ^ (2 : ℕ)) := by
  intro x1 hx1
  exact sq_nonneg _
