import Mathlib

/-!
Small-range cut: the hypotheses `x1 ≤ 0` and `(10 : ℝ) ^ 12 < x1` are contradictory, since
`(10 : ℝ) ^ 12 > 0`.  Hence the statement is vacuously true.
-/

theorem Conjectures.Cuts.Taskdef6b65728a6232e8623884b :
    ∀ x1 ≤ (0 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x5 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x5 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x5) + (1 : ℝ) / ↑↑x5)) + 6836e-9 / Real.log x1 := by
  intro x1 hx1 hx2 _hx3
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (12 : ℕ) := by positivity
  linarith
