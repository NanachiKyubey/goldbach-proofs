import Mathlib

-- child 1 zh: Real.exp 100 小于 x1 且 x1 不超过 10 的 15 次幂时，倒数素数和不超过同一条显式上界。
-- child 1 en: For x1 above Real.exp 100 and at most the fifteenth power of ten, the reciprocal prime sum obeys the same explicit upper bound.
-- child 2 zh: x1 超过 10 的 15 次幂的尾段上，倒数素数和不超过同一条显式上界。
-- child 2 en: On the tail where x1 exceeds the fifteenth power of ten, the reciprocal prime sum obeys the same explicit upper bound.

theorem Conjectures.Cuts.Cute885d11f005afa349a275152
    (h₁ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ 15 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1))
    (h₂ : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ 15 < x1 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1)) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  intro x1 hx
  by_cases hcut : x1 ≤ (10 : ℝ) ^ 15
  · exact h₁ x1 hx hcut
  · exact h₂ x1 hx (lt_of_not_ge hcut)
