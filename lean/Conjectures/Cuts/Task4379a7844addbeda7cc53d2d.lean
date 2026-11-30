import Mathlib

/-!
Small-range cut: the bound `x1 ≤ 0` is incompatible with the window
`10^6 < x1 ≤ 10^12`, since `0 < 10^6`.  Hence the hypotheses are contradictory
and every conclusion follows.
-/

theorem Conjectures.Cuts.Task4379a7844addbeda7cc53d2d :
    ∀ x1 ≤ (0 : ℝ), (10 : ℝ) ^ (6 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + 0.261497 + (2 : ℝ) / (√x1 * Real.log x1) := by
  intro x1 hx0 hx1 _hx2
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (6 : ℕ) := by positivity
  linarith
