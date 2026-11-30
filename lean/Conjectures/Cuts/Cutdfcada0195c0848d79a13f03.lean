import Mathlib

-- child 1 zh: 残差带前半 10^12 ≤ k < 10^26 上的素数倒数和上界。
-- child 1 en: The reciprocal prime sum upper bound on the lower band 10^12 <= k < 10^26.
-- child 2 zh: 残差带后半 10^26 ≤ k < 10^40 上的同一上界。
-- child 2 en: The same upper bound on the upper band 10^26 <= k < 10^40.

theorem Conjectures.Cuts.Cutdfcada0195c0848d79a13f03
    (h1 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → x2 < (10 : ℕ) ^ (26 : ℕ) → ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log ↑x2) + x1 + 6836e-9 / Real.log ↑x2)
    (h2 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (26 : ℕ) ≤ x2 → x2 < (10 : ℕ) ^ (40 : ℕ) → ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log ↑x2) + x1 + 6836e-9 / Real.log ↑x2) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → x2 < (10 : ℕ) ^ (40 : ℕ) → ∑ x5 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log ↑x2) + x1 + 6836e-9 / Real.log ↑x2) := by
  intro x1 x2 h12 h40
  by_cases hcut : x2 < (10 : ℕ) ^ (26 : ℕ)
  · exact h1 x2 h12 hcut
  · exact h2 x2 (by omega) h40
