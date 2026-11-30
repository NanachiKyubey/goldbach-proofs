import Mathlib

-- child 1 zh: 在 10^12 < x <= 10^15 上证明 Mertens 倒数素数和上界。
-- child 1 en: Prove the Mertens reciprocal-prime upper bound on the lower sub-range 10^12 < x <= 10^15.
-- child 2 zh: 在 10^15 < x <= 10^19 上证明 Mertens 倒数素数和上界。
-- child 2 en: Prove the Mertens reciprocal-prime upper bound on the upper sub-range 10^15 < x <= 10^19.

theorem Conjectures.Cuts.Cut2193697447a34883feb7f94e
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) →
      ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤
        Real.log (Real.log x1) +
          (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) +
          6836e-9 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤
        Real.log (Real.log x1) +
          (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) +
          6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) := by
  intro x1 hx12 hx19
  by_cases hx15 : x1 ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h₁ x1 hx12 hx15
  · exact h₂ x1 (lt_of_not_ge hx15) hx19
