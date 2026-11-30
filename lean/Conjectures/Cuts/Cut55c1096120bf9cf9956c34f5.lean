import Mathlib

-- child 1 zh: 参数不超过十的二十次方时，theta 的显式下界成立。
-- child 1 en: Up to ten to the twentieth the explicit lower bound for theta holds.
-- child 2 zh: 参数超过十的二十次方时同一下界成立。
-- child 2 en: Beyond ten to the twentieth the same lower bound holds.

theorem Conjectures.Cuts.Cut55c1096120bf9cf9956c34f5
    (h0 : ∀ (x1 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x1 → (x1 ≤ (10 : ℕ) ^ (20 : ℕ)) → ((1 : ℝ) - 2e-7) * (↑x1 : ℝ) ≤ ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, Real.log (↑x3 : ℝ))
    (h2 : ∀ (x1 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x1 → ((10 : ℕ) ^ (20 : ℕ) < x1) → ((1 : ℝ) - 2e-7) * (↑x1 : ℝ) ≤ ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, Real.log (↑x3 : ℝ)) :
    (∀ (x1 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x1 → ((1 : ℝ) - 2e-7) * (↑x1 : ℝ) ≤ ∑ x3 ∈ Finset.range x1 with Nat.Prime x3, Real.log (↑x3 : ℝ)) := by
  intro x1 h19
  by_cases h : x1 ≤ (10 : ℕ) ^ (20 : ℕ)
  · exact h0 x1 h19 h
  · exact h2 x1 h19 (lt_of_not_ge h)
