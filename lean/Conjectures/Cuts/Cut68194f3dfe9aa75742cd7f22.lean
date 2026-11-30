import Mathlib

-- child 1 zh: 在 10^15 < x ≤ 10^19 上证明 Mertens 倒数素数和的显式下界。
-- child 1 en: Prove the explicit reciprocal-prime lower bound on the finite upper band.
-- child 2 zh: 在 10^19 < x 上证明 Mertens 倒数素数和的显式下界。
-- child 2 en: Prove the explicit reciprocal-prime lower bound beyond the finite band.
-- The range split is routine and leaves the explicit theta-input gap described in Discussion 5415 to the children.

theorem Conjectures.Cuts.Cut68194f3dfe9aa75742cd7f22
    (hMid : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ 15 < x → x ≤ (10 : ℝ) ^ 19 →
        Real.log (Real.log x) + M0 - (2964e-9 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hTail : let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ 19 < x →
        Real.log (Real.log x) + M0 - (2964e-9 : ℝ) / Real.log x ≤
          ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  dsimp only
  intro x hx
  by_cases hx19 : x ≤ (10 : ℝ) ^ 19
  · exact hMid x hx hx19
  · exact hTail x (lt_of_not_ge hx19)
