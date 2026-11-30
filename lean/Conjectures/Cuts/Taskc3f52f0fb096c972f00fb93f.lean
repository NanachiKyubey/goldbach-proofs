import Mathlib

/-!
# L-goldbach-cut-c3f52f0fb096c972f00fb93f

Small range: for every `x1` at most `0` the remaining conditions hold.

The quantified hypothesis pair `x1 ≤ 0` and `0 < x1` is contradictory, so the
statement holds vacuously.
-/

theorem Conjectures.Cuts.Taskc3f52f0fb096c972f00fb93f :
    ∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x8 : ℝ) → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card : ℝ) ≤ x5 * (↑x8 : ℝ) ^ ((1 : ℝ) - x4) := by
  intro x1 h1 h2
  linarith
