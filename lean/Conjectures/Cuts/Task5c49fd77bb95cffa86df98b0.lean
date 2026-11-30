import Mathlib

/-!
Cut `L-goldbach-cut-5c49fd77bb95cffa86df98b0` (route `exceptions`).

Method.  The statement begins `∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ...`, i.e. it universally
quantifies over a real `x1` carrying simultaneously the hypotheses `x1 ≤ 0` and `0 < x1`.  These
two hypotheses are contradictory, so the implication is vacuously true and the whole remaining
body of the statement (the choice of `x5`, the threshold `x6` and the cardinality comparison for
the filtered finset of exceptional even numbers) is never reached.  No number-theoretic input is
needed: `linarith` closes the goal from the two bounds alone.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task5c49fd77bb95cffa86df98b0_aux

end Conjectures.Cuts.Task5c49fd77bb95cffa86df98b0_aux

theorem Conjectures.Cuts.Task5c49fd77bb95cffa86df98b0 :
    ∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x8 : ℝ) → (↑x8 : ℝ) < (↑x7 : ℝ) ^ (1 / 2 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4 := by
  intro x1 hle hpos
  linarith
