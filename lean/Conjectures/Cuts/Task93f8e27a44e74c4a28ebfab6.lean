import Mathlib

/-!
# L-goldbach-cut-93f8e27a44e74c4a28ebfab6

Small range: for every `x1` at most `0`, the remaining conditions hold.

The formal statement carries the two side conditions `x1 ≤ 0` and `0 < x1` on the real
parameter `x1`, so no real number satisfies them and the quantified statement is vacuous.
-/

theorem Conjectures.Cuts.Task93f8e27a44e74c4a28ebfab6 :
    ∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x8 : ℝ) → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card : ℝ) ≤ x5 * (↑x8 : ℝ) ^ ((1 : ℝ) - x4) := by
  intro x1 hx1 hx2
  linarith
