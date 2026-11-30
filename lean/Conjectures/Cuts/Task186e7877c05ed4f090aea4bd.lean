import Mathlib
import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f

theorem Conjectures.Cuts.Task186e7877c05ed4f090aea4bd :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x hlo _ hhi
  exact (abs_le.mp (Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f x hlo hhi)).1
