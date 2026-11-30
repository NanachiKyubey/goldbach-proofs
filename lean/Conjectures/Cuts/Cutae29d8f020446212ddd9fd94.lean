import Mathlib

-- child 1 zh: 有界段 10^18 < x ≤ 10^20 上的显式 Mertens 下界。
-- child 1 en: The explicit Mertens lower bound on the bounded range 10^18 < x <= 10^20.
-- child 2 zh: 尾部 x > 10^20 上的同一下界。
-- child 2 en: The same lower bound on the tail x > 10^20.

theorem Conjectures.Cuts.Cutae29d8f020446212ddd9fd94
    (h1 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (18 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (20 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4)
    (h2 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (20 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (18 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4) := by
  intro x1 x2 h18
  by_cases hcut : x2 ≤ (10 : ℝ) ^ (20 : ℕ)
  · exact h1 x2 h18 hcut
  · exact h2 x2 (lt_of_not_ge hcut)
