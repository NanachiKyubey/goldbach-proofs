import Mathlib

/-!
Elementary positivity on the window `[10^10, 10^12]`: the lower bound `10 ^ 10 ≤ x1` forces
`0 ≤ x1`, since `(10 : ℝ) ^ (10 : ℕ) > 0`.  Only the lower-bound hypothesis is used; the upper
bound `x1 ≤ 10 ^ 12` is irrelevant.
-/

theorem Conjectures.Cuts.Task2dd9317b2521920ea241f600 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → (0 : ℝ) ≤ x1 := by
  intro x1 hx1 _hx2
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (10 : ℕ) := by positivity
  linarith
