import Mathlib

-- child 1 zh: 冻结中段区间 (10^12, exp 100] 的下半段 (10^12, exp 50] 上的同一倒数素数和上界。
-- child 1 en: The same reciprocal prime sum upper bound restricted to the lower half (10^12, exp 50] of the frozen middle range.
-- child 2 zh: 冻结中段区间 (10^12, exp 100] 的上半段 (exp 50, exp 100] 上的同一倒数素数和上界。
-- child 2 en: The same reciprocal prime sum upper bound restricted to the upper half (exp 50, exp 100] of the frozen middle range.

theorem Conjectures.Cuts.Cutbe31a1b3d0d658af973d0079 (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (50 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → Real.exp (50 : ℝ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) : (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  intro x hlow hhigh
  by_cases h : x ≤ Real.exp (50 : ℝ)
  · exact h₁ x hlow h
  · exact h₂ x hlow (lt_of_not_ge h) hhigh
