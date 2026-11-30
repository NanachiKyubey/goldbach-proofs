import Mathlib
import Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed

theorem Conjectures.Cuts.Task58e8d3c3fbe8538117030d77 :
    (∀ (x1 : ℝ), (8000000000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x h1 h2
  exact Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed x (le_trans (by norm_num) h1) h2
