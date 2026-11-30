import Mathlib

theorem Conjectures.Cuts.Task8a331c492f6e4733011bad66 : (∀ x1 ≤ (0 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4) := by
  intro x hx h
  exact ((Real.exp_pos 100).trans h).not_ge hx |>.elim
