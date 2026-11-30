import Mathlib

/- L-goldbach-cut-7d04a6b41b8702da8dbd47c5, module Conjectures.Cuts.Cut3e2679c4504fdba23149b2d9.
   child 1 zh: 区间 (10^15, 10^16] 上，倒数素数和不超过 Mertens 主项加余项。
   child 1 en: On the first decade the reciprocal prime sum stays under the Mertens main term.
   child 2 zh: 区间 (10^16, 10^17] 上，倒数素数和不超过 Mertens 主项加余项。
   child 2 en: On the second decade the reciprocal prime sum stays under the Mertens main term.
   child 3 zh: 区间 (10^17, 10^18] 上，倒数素数和不超过 Mertens 主项加余项。
   child 3 en: On the third decade the reciprocal prime sum stays under the Mertens main term.
   child 4 zh: 区间 (10^18, 10^19] 上，倒数素数和不超过 Mertens 主项加余项。
   child 4 en: On the last decade the reciprocal prime sum stays under the Mertens main term.
   The parent spans four decades, so the four children are its four decades in order. -/

theorem Conjectures.Cuts.Cut3e2679c4504fdba23149b2d9
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (16 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (16 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1)
    (h₃ : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1)
    (h₄ : ∀ (x1 : ℝ), (10 : ℝ) ^ (18 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1) := by
  intro x1 hlow hhigh
  by_cases hd1 : x1 ≤ (10 : ℝ) ^ (16 : ℕ)
  · exact h₁ x1 hlow hd1
  · by_cases hd2 : x1 ≤ (10 : ℝ) ^ (17 : ℕ)
    · exact h₂ x1 (not_le.mp hd1) hd2
    · by_cases hd3 : x1 ≤ (10 : ℝ) ^ (18 : ℕ)
      · exact h₃ x1 (not_le.mp hd2) hd3
      · exact h₄ x1 (not_le.mp hd3) hhigh
