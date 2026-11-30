import Mathlib

-- child 1 zh: Real.exp (100 : ℝ) < x1 且 x1 不超过 (10 : ℝ) ^ 15 时，结论成立。
-- child 1 en: The statement holds for x1 bounded above by (10 : ℝ) ^ 15.
-- child 2 zh: x1 超过 (10 : ℝ) ^ 15 的尾段上，结论成立。
-- child 2 en: The statement holds on the tail where x1 exceeds (10 : ℝ) ^ 15.

theorem Conjectures.Cuts.Cut6ecf9f695df55f9ee977fbeb
    (h₁ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ 15 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ)))
    (h₂ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ 15 < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ))) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ)) := by
  intro x1 hx
  by_cases hcut : x1 ≤ (10 : ℝ) ^ 15
  · exact h₁ x1 hx hcut
  · exact h₂ x1 hx (lt_of_not_ge hcut)
