import Mathlib

-- child 1 zh: 在 exp(100) < x 且 log x ≤ 3000 上证明 Mertens 倒数素数和的显式下界。
-- child 1 en: Prove the explicit reciprocal-prime lower bound on the logarithmic transition range.
-- child 2 zh: 在 exp(100) < x 且 3000 ≤ log x 上证明同一显式下界。
-- child 2 en: Prove the same explicit lower bound on the logarithmic infinite tail.

theorem Conjectures.Cuts.Cut2118bc34506878d05e78e0cd
    (hMid : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, Real.exp 100 < x → Real.log x ≤ 3000 →
        Real.log (Real.log x) + M0 - (2964e-9 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hTail : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, Real.exp 100 < x → 3000 ≤ Real.log x →
        Real.log (Real.log x) + M0 - (2964e-9 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤ ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ)) := by
  intro x hx
  by_cases hlog : Real.log x ≤ 3000
  · exact hMid x hx hlog
  · exact hTail x hx (le_of_not_ge hlog)
