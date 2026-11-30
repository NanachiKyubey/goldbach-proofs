import Mathlib

-- child 1 zh: 左半 10^17 < x ≤ 10^18 上的显式 Mertens 下界。
-- child 1 en: The explicit Mertens lower bound on the left half 10^17 < x <= 10^18.
-- child 2 zh: 右半 10^18 < x ≤ 10^19 上的同一下界。
-- child 2 en: The same lower bound on the right half 10^18 < x <= 10^19.

theorem Conjectures.Cuts.Cutec46d16a0907a280604f5400
    (h1 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (17 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (18 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5)
    (h2 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (18 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (17 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (19 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5) := by
  intro x1 x2 h17 h19
  by_cases hcut : x2 ≤ (10 : ℝ) ^ (18 : ℕ)
  · exact h1 x2 h17 hcut
  · exact h2 x2 (lt_of_not_ge hcut) h19
