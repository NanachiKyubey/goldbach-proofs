import Mathlib

-- child 1 zh: 在 10^12 < x ≤ e^50 的短程段上证明 Mertens 素数倒数和的显式单侧上界。
-- child 1 en: Explicit one-sided Mertens reciprocal-prime bound on the short range 10^12 < x <= exp 50.
-- child 2 zh: 在 e^50 ≤ x ≤ e^100 的长程段上证明同一显式单侧上界。
-- child 2 en: The same explicit one-sided bound on the long range exp 50 <= x <= exp 100.

theorem Conjectures.Cuts.Cut8aa6474c60c7974cfdaa3003
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (50 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), Real.exp (50 : ℝ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  intro x1 hx1 hx2
  by_cases h : x1 ≤ Real.exp (50 : ℝ)
  · exact h₁ x1 hx1 h
  · exact h₂ x1 (le_of_lt (lt_of_not_ge h)) hx2
