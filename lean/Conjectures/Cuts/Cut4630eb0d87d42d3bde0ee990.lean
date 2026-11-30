import Mathlib

-- child 1 zh: 在 exp(10) < x ≤ 10^12 上证明 Mertens 倒数素数和的显式单侧下界。
-- child 1 en: Prove the explicit lower reciprocal-prime bound on the middle range.
-- child 2 zh: 在 exp(10) < x ≤ 10^12 上证明 Mertens 倒数素数和的显式单侧上界。
-- child 2 en: Prove the explicit upper reciprocal-prime bound on the middle range.

theorem Conjectures.Cuts.Cut4630eb0d87d42d3bde0ee990
    (hLower : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 →
        Real.log (Real.log x) + M0 - (2964e-9 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hUpper : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 →
        (∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (Real.log x) + M0 + (2 : ℝ) / (Real.sqrt x * Real.log x)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), Real.exp (10 : ℝ) < x2 → x2 ≤ (10 : ℝ) ^ (12 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  dsimp only
  intro x hxlower hxupper
  exact ⟨hLower x hxlower hxupper, hUpper x hxlower hxupper⟩
