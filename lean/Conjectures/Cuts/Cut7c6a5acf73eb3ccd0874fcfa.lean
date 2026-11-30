import Mathlib

-- child 1 zh: 在 x > exp(100) 上证明 Mertens 倒数素数和的显式单侧下界。
-- child 1 en: Prove the explicit one-sided lower bound for the Mertens reciprocal-prime sum for x > exp(100).
-- child 2 zh: 在 x > exp(100) 上证明 Mertens 倒数素和的显式单侧上界。
-- child 2 en: Prove the explicit one-sided upper bound for the Mertens reciprocal-prime sum for x > exp(100).

theorem Conjectures.Cuts.Cut7c6a5acf73eb3ccd0874fcfa
    (h₁ : ∀ x : ℝ, Real.exp 100 < x →
      Real.log (Real.log x) + (Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) -
        2964e-9 / Real.log x ≤
        ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (h₂ : ∀ x : ℝ, Real.exp 100 < x →
      (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log x) + (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))) +
          6836e-9 / Real.log x) :
    (∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 →
      Real.log (Real.log x1) + (Real.eulerMascheroniConstant +
        ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) +
          (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) - 2964e-9 / Real.log x1 ≤
        ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ∧
      ∑ x3 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x3, (1 : ℝ) / (↑x3 : ℝ) ≤
        Real.log (Real.log x1) + (Real.eulerMascheroniConstant +
          ∑' (x3 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ)) +
            (1 : ℝ) / (↑(↑x3 : ℕ) : ℝ))) + 6836e-9 / Real.log x1) := by
  classical
  intro x hx
  exact ⟨h₁ x hx, h₂ x hx⟩
