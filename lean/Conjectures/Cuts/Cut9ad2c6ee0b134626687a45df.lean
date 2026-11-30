import Mathlib

-- child 1 zh: 有界段 10^19 < n ≤ 10^20 上的素数对数和下界。
-- child 1 en: The prime log-sum lower bound on the bounded range 10^19 < n <= 10^20.
-- child 2 zh: 尾部 n > 10^20 上的同一下界。
-- child 2 en: The same lower bound on the tail n > 10^20.

theorem Conjectures.Cuts.Cut9ad2c6ee0b134626687a45df
    (h1 : ∀ (x1 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x1 → x1 ≤ (10 : ℕ) ^ (20 : ℕ) → ((1 : ℝ) - 2e-7) * (↑x1 : ℝ) ≤ ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, Real.log (↑x3 : ℝ))
    (h2 : ∀ (x1 : ℕ), (10 : ℕ) ^ (20 : ℕ) < x1 → ((1 : ℝ) - 2e-7) * (↑x1 : ℝ) ≤ ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, Real.log (↑x3 : ℝ)) :
    (∀ (x1 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x1 → ((1 : ℝ) - 2e-7) * (↑x1 : ℝ) ≤ ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, Real.log (↑x3 : ℝ)) := by
  intro x h19
  by_cases hcut : x ≤ (10 : ℕ) ^ (20 : ℕ)
  · exact h1 x h19 hcut
  · exact h2 x (lt_of_not_ge hcut)
