import Mathlib

-- child 1 zh: 在有界范围内建立上界。 child 1 en: Establish the upper bound on the bounded range.
-- child 2 zh: 在尾部范围内建立上界。 child 2 en: Establish the upper bound on the tail.
theorem Conjectures.Cuts.Cutd141fa6cd13d2889adf10603
    (h₁ : ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → (10 : ℝ) ^ (25 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (30 : ℕ) → ∑ x6 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x6 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x6) + (1 : ℝ) / ↑↑x6)) + 6836e-9 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (30 : ℕ) < x1 → ∑ x6 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x6 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x6) + (1 : ℝ) / ↑↑x6)) + 6836e-9 / Real.log x1) : (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → (10 : ℝ) ^ (19 : ℕ) < x1 → (10 : ℝ) ^ (15 : ℕ) < x1 → (10 : ℝ) ^ (25 : ℕ) < x1 → ∑ x6 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x6, (1 : ℝ) / ↑x6 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x6 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x6) + (1 : ℝ) / ↑↑x6)) + 6836e-9 / Real.log x1) := by
  intro x1 hxexp hx19 hx15 hx25
  by_cases hx : x1 ≤ (10 : ℝ) ^ (30 : ℕ)
  · exact h₁ x1 hxexp hx19 hx15 hx25 hx
  · exact h₂ x1 (lt_of_not_ge hx)
