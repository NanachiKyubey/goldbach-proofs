import Mathlib

-- child 1 zh: Real.exp (100 : ℝ) < x1 且 x1 不超过 (10 : ℝ) ^ 19 时，结论成立。
-- child 1 en: The statement holds for x1 bounded above by (10 : ℝ) ^ 19.
-- child 2 zh: x1 超过 (10 : ℝ) ^ 19 的尾段上，结论成立。
-- child 2 en: The statement holds on the tail where x1 exceeds (10 : ℝ) ^ 19.

theorem Conjectures.Cuts.Cut8823f9fd2c6ab9b3c27ef89e
    (h₁ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ 19 → (10 : ℝ) ^ (15 : ℕ) < x1 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1))
    (h₂ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ 19 < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1)) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) := by
  intro x1 hx
  by_cases hcut : x1 ≤ (10 : ℝ) ^ 19
  · exact h₁ x1 hx hcut
  · exact h₂ x1 hx (lt_of_not_ge hcut)
