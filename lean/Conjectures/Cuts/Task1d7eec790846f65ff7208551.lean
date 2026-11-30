import Mathlib

/-- For `X ≥ 3` the natural logarithm is strictly positive: `X ≥ 3 > 1`, and `log` is
strictly positive above `1` (`Real.log_pos`). -/
theorem Conjectures.Cuts.Task1d7eec790846f65ff7208551 :
    ∀ (x1 : ℕ), (3 : ℕ) ≤ x1 → (0 : ℝ) < Real.log ↑x1 := by
  intro x1 hx1
  have hgt : (1 : ℝ) < (x1 : ℝ) := by exact_mod_cast (show 1 < x1 by omega)
  exact Real.log_pos hgt
