import Mathlib

theorem Conjectures.Cuts.Cut444019390a6584064abb6cbc
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ (x6 x7 : ℕ),               x5 ≤ x6 →                 x7 ≤ x6 →                   ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 →                     have x11 : Finset ℕ := {x11 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x11 ∧ Even x11};                     have x12 : Finset ℕ := {x12 ∈ x11 | ∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)};                     ↑x12.card + x4 * ↑x7 / Real.log ↑x6 ^ x1 ≥ ↑x11.card)
    (h2 : ∀ (x1 : ℝ), (1 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ (x6 x7 : ℕ),               x5 ≤ x6 →                 x7 ≤ x6 →                   ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 →                     have x11 : Finset ℕ := {x11 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x11 ∧ Even x11};                     have x12 : Finset ℕ := {x12 ∈ x11 | ∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)};                     ↑x12.card + x4 * ↑x7 / Real.log ↑x6 ^ x1 ≥ ↑x11.card) :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ (x6 x7 : ℕ),               x5 ≤ x6 →                 x7 ≤ x6 →                   ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 →                     have x11 : Finset ℕ := {x11 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x11 ∧ Even x11};                     have x12 : Finset ℕ := {x12 ∈ x11 | ∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13)};                     ↑x12.card + x4 * ↑x7 / Real.log ↑x6 ^ x1 ≥ ↑x11.card := by
  intro x1 hx1
  by_cases hx : x1 ≤ (1 : ℝ)
  · exact h1 x1 hx1 hx
  · exact h2 x1 (lt_of_not_ge hx)
