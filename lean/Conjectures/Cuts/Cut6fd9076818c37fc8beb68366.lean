import Mathlib

-- child 1 zh: 中段：x 在 10^12 到 10^15 之间时的素数倒数和上界。
-- child 1 en: Middle band: the reciprocal prime sum upper bound for x between 10^12 and 10^15.
-- child 2 zh: 尾段：x 大于 10^15 时的同一上界。
-- child 2 en: Tail band: the same upper bound for x greater than 10^15.

theorem Conjectures.Cuts.Cut6fd9076818c37fc8beb68366 (h₁ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → x2 ≤ (10 : ℕ) ^ (15 : ℕ) → ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log (↑x2 : ℝ)) + x1 + 6836e-9 / Real.log (↑x2 : ℝ)) (h₂ : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → (10 : ℕ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log (↑x2 : ℝ)) + x1 + 6836e-9 / Real.log (↑x2 : ℝ)) : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℕ), (10 : ℕ) ^ (12 : ℕ) ≤ x2 → ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log (↑x2 : ℝ)) + x1 + 6836e-9 / Real.log (↑x2 : ℝ)) := by
  dsimp only
  intro x2 hx
  by_cases hle : x2 ≤ (10 : ℕ) ^ (15 : ℕ)
  · exact h₁ x2 hx hle
  · exact h₂ x2 hx (lt_of_not_ge hle)
