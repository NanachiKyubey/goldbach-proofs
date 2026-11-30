import Mathlib
import Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed
-- Derived from L-goldbach-cut-670f9d4e3ff2b80ff35d23ed (Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed): one side of its absolute-value bound, specialised to the shared interval.

theorem Conjectures.Cuts.Task7e5ff2005703b9a02b246dae : (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → (10 : ℝ) ^ (9 : ℕ) ≤ x1 → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1) := by
  intro x1 h8 h10 h9
  have h := Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed x1 h9 h10
  exact (abs_le.mp h).1
