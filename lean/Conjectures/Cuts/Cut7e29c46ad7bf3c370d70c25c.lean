import Mathlib

-- child 1 zh: 在 10^15 < x ≤ 10^19 上证明 Mertens 倒数素数和的显式上界。
-- child 1 en: Prove the explicit reciprocal-prime upper bound on the finite upper band.
-- child 2 zh: 在 10^19 < x 上证明 Mertens 倒数素数和的显式上界。
-- child 2 en: Prove the explicit reciprocal-prime upper bound beyond the finite band.

theorem Conjectures.Cuts.Cut7e29c46ad7bf3c370d70c25c
    (hMid : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ 15 < x → x ≤ (10 : ℝ) ^ 19 →
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log x) + M0 + (6836e-9 : ℝ) / Real.log x)
    (hTail : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ 19 < x →
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log x) + M0 + (6836e-9 : ℝ) / Real.log x) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) := by
  dsimp only
  intro x hx
  by_cases hx19 : x ≤ (10 : ℝ) ^ 19
  · exact hMid x hx hx19
  · exact hTail x (lt_of_not_ge hx19)
