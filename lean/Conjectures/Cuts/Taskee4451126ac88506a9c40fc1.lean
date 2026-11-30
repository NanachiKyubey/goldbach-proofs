import Mathlib

theorem Conjectures.Cuts.Taskee4451126ac88506a9c40fc1 : (∀ x1 ≤ (0 : ℝ), Real.exp (100 : ℝ) < x1 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) := by
  intro x1 hx1 hx2
  have hpos : (0 : ℝ) < Real.exp (100 : ℝ) := Real.exp_pos 100
  linarith
