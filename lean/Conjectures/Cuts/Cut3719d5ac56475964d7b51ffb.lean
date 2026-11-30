import Mathlib

-- child 1 zh: 在整数网格 (10^8, 10^10] 上证明同一条素数倒数和离散下界。
-- child 1 en: Prove the same discrete reciprocal-prime lower bound on the integer grid (10^8, 10^10].
-- child 2 zh: 在整数网格 (10^10, 10^12] 上证明同一条素数倒数和离散下界。
-- child 2 en: Prove the same discrete reciprocal-prime lower bound on the integer grid (10^10, 10^12].

theorem Conjectures.Cuts.Cut3719d5ac56475964d7b51ffb
    (h₁ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (10 : ℕ) → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5))
    (h₂ : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (10 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5)) :
    (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℕ), (10 : ℕ) ^ (8 : ℕ) < x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) → Real.log (Real.log ↑x2) + x1 - 2964e-9 / Real.log ↑x2 ≤ ∑ x5 ∈ Finset.range x2 with Nat.Prime x5, (1 : ℝ) / ↑x5) := by
  dsimp only
  intro x2 hA hB
  by_cases h : x2 ≤ (10 : ℕ) ^ (10 : ℕ)
  · exact h₁ x2 hA h
  · exact h₂ x2 (lt_of_not_ge h) hB
