import Mathlib

/-!
# Cut premise 1/2 of `L-joshi-abc-cut-e91f4e1792eeb07d827f4ddc`

The cut asks for a positive constant `x1` with `x2 ^ 2 ≤ x1 * x2 ^ (3 : ℝ)` for every real
`x2 ≥ 1`.  Taking `x1 = 1` the claim reduces to `x2 ^ 2 ≤ x2 ^ 3`, and for `x2 ≥ 1` the real
cube rewrites as `x2 ^ (2 : ℕ) * x2` (splitting the exponent with `Real.rpow_add` and turning
the natural exponent back with `Real.rpow_natCast`), so the inequality is `x2 ^ 2 ≤ x2 ^ 2 * x2`.
No height machinery is needed for this premise.
-/

theorem Conjectures.Cuts.Task4b0ae5c06bc19189e2229316 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℝ), (1 : ℝ) ≤ x2 → x2 ^ (2 : ℕ) ≤ x1 * x2 ^ (3 : ℝ) := by
  refine ⟨1, by norm_num, ?_⟩
  intro x2 hx2
  have hpos : (0 : ℝ) < x2 := by linarith
  have h3 : x2 ^ (3 : ℝ) = x2 ^ (2 : ℕ) * x2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.rpow_natCast]
  rw [h3, one_mul]
  nlinarith
