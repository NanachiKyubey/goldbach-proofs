import Mathlib

-- child 1 zh: 有界段 exp 100 < x ≤ exp 200 上的素数倒数和上界。
-- child 1 en: The reciprocal prime sum upper bound on the bounded range exp 100 < x <= exp 200.
-- child 2 zh: 尾部 x > exp 200 上的同一上界。
-- child 2 en: The same upper bound on the tail x > exp 200.

theorem Conjectures.Cuts.Cut3ca788e2c8573747948287b6
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.exp (100 : ℝ) < x1 → x1 ≤ Real.exp (200 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1)
    (h2 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.exp (200 : ℝ) < x1 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → Real.exp (100 : ℝ) < x1 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) := by
  intro x h0 h100
  by_cases hcut : x ≤ Real.exp (200 : ℝ)
  · exact h1 x h0 h100 hcut
  · exact h2 x h0 (lt_of_not_ge hcut)
