import Mathlib

/-- The weight `X / (log X)^2` is strictly positive for `X ≥ 2`: the numerator is positive
because `X ≥ 2 > 0`, and the squared logarithm in the denominator is positive because
`log` is strictly positive above `1` (`X ≥ 2 > 1`). -/
theorem Conjectures.Cuts.Taskb1bc5e32f56899629c2a5ec8 :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → (0 : ℝ) < ↑x1 / Real.log ↑x1 ^ (2 : ℕ) := by
  intro x1 hx1
  have hx1pos : (0 : ℝ) < (x1 : ℝ) := by exact_mod_cast (show 0 < x1 by omega)
  have hgt : (1 : ℝ) < (x1 : ℝ) := by exact_mod_cast (show 1 < x1 by omega)
  have hlog : 0 < Real.log (x1 : ℝ) := Real.log_pos hgt
  exact div_pos hx1pos (pow_pos hlog 2)
