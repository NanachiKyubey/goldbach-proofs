import Mathlib

-- child 1 zh: 在 exp(100) < x 且 log x ≤ 3000 上证明 Mertens 倒数素数和的显式上界。
-- child 1 en: Prove the explicit reciprocal-prime upper bound on the logarithmic transition range.
-- child 2 zh: 在 exp(100) < x 且 3000 ≤ log x 上证明同一显式上界。
-- child 2 en: Prove the same explicit upper bound on the logarithmic infinite tail.

theorem Conjectures.Cuts.Cut738bdabb974c8444ed70eb72
    (hMid : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, Real.exp 100 < x → Real.log x ≤ 3000 →
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log x) + M0 + (6836e-9 : ℝ) / Real.log x)
    (hTail : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, Real.exp 100 < x → 3000 ≤ Real.log x →
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log x) + M0 + (6836e-9 : ℝ) / Real.log x) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  intro x hx
  by_cases hlog : Real.log x ≤ 3000
  · exact hMid x hx hlog
  · exact hTail x hx (le_of_not_ge hlog)
