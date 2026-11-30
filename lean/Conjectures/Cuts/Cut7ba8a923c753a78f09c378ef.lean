import Mathlib

-- child 1 zh: 平方网格低段 x1 < 10^7 上，Mertens 型上界成立。
-- child 1 en: On the low part of the square grid, x1 < 10^7, the Mertens-type upper bound holds.
-- child 2 zh: 平方网格高段 10^7 ≤ x1 上，同一上界成立。
-- child 2 en: On the high part of the square grid, 10^7 <= x1, the same upper bound holds.
theorem Conjectures.Cuts.Cut7ba8a923c753a78f09c378ef
    (h₁ : ∀ (x1 : ℕ), (320000 : ℕ) ≤ x1 → x1 < (32000000 : ℕ) → x1 < (10000000 : ℕ) →
      have x4 : ℕ := (2 : ℕ) ^ (64 : ℕ); have x5 : ℕ := (x1 + (1 : ℕ)) ^ (2 : ℕ) / (1024 : ℕ); have x6 : ℝ := (↑x1 : ℝ) ^ (2 : ℕ) / (1024 : ℝ); have x7 : ℝ := ((↑x1 : ℝ) + (1 : ℝ)) ^ (2 : ℕ) / (1024 : ℝ); (↑(∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with Nat.Prime x8, ((x4 - (1 : ℕ)) / x8 + (1 : ℕ))) : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x6) + 0.2614972128 + (2 : ℝ) / (((↑x1 : ℝ) + (1 : ℝ)) / (32 : ℝ) * Real.log x7))
    (h₂ : ∀ (x1 : ℕ), (320000 : ℕ) ≤ x1 → x1 < (32000000 : ℕ) → ¬ x1 < (10000000 : ℕ) →
      have x4 : ℕ := (2 : ℕ) ^ (64 : ℕ); have x5 : ℕ := (x1 + (1 : ℕ)) ^ (2 : ℕ) / (1024 : ℕ); have x6 : ℝ := (↑x1 : ℝ) ^ (2 : ℕ) / (1024 : ℝ); have x7 : ℝ := ((↑x1 : ℝ) + (1 : ℝ)) ^ (2 : ℕ) / (1024 : ℝ); (↑(∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with Nat.Prime x8, ((x4 - (1 : ℕ)) / x8 + (1 : ℕ))) : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x6) + 0.2614972128 + (2 : ℝ) / (((↑x1 : ℝ) + (1 : ℝ)) / (32 : ℝ) * Real.log x7))
    : (∀ (x1 : ℕ), (320000 : ℕ) ≤ x1 → x1 < (32000000 : ℕ) →
      have x4 : ℕ := (2 : ℕ) ^ (64 : ℕ); have x5 : ℕ := (x1 + (1 : ℕ)) ^ (2 : ℕ) / (1024 : ℕ); have x6 : ℝ := (↑x1 : ℝ) ^ (2 : ℕ) / (1024 : ℝ); have x7 : ℝ := ((↑x1 : ℝ) + (1 : ℝ)) ^ (2 : ℕ) / (1024 : ℝ); (↑(∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with Nat.Prime x8, ((x4 - (1 : ℕ)) / x8 + (1 : ℕ))) : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x6) + 0.2614972128 + (2 : ℝ) / (((↑x1 : ℝ) + (1 : ℝ)) / (32 : ℝ) * Real.log x7)) := by
  intro x1 h1 h2
  by_cases hcut : x1 < 10000000
  · exact h₁ x1 h1 h2 hcut
  · exact h₂ x1 h1 h2 hcut
