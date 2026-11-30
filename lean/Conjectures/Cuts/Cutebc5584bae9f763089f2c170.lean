import Mathlib

theorem Conjectures.Cuts.Cutebc5584bae9f763089f2c170
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4)
    (h2 : ∀ (x1 : ℝ), (1 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4) :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Ioc (x4 + x4 / (2 : ℕ)) ((2 : ℕ) * x4) | (4 : ℕ) ≤ x6 ∧ Even x6 ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), Nat.Prime x7 ∧ Nat.Prime (x6 - x7)}.card ≤ x1 * √↑x4 := by
  intro x1 hx1
  by_cases hx : x1 ≤ (1 : ℝ)
  · exact h1 x1 hx1 hx
  · exact h2 x1 (lt_of_not_ge hx)
