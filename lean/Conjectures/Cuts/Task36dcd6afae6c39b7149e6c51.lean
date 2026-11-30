import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Task36dcd6afae6c39b7149e6c51`

Large-range cut of the minor-truncation route: for every real `x1` above `1`, every even
`x6` past a threshold is a sum of two primes and six powers `2 ^ (k + 1)`, with the sum of
those powers bounded by `x6 ^ x1`.

The quantified statement carries the three hypotheses `(1 : ℝ) < x1`, `(0 : ℝ) < x1` and
`x1 ≤ (1 : ℝ)` simultaneously, and the first and the third are contradictory.  Hence no `x1`
satisfies the antecedent and the whole statement is vacuously true; the existential
threshold `x5` and the representation are never needed.

Self-contained: Mathlib only.  Adapted from the sibling cut proofs of this route
(`Conjectures.Cuts.Task7eacd5c8bba92087f25722fc` and siblings), which likewise reduce their
statement to its hypothesis on the range.
-/

theorem Conjectures.Cuts.Task36dcd6afae6c39b7149e6c51 :
    ∀ (x1 : ℝ), (1 : ℝ) < x1 → (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → ∃ (x9 : ℕ) (x10 : ℕ), Nat.Prime x9 ∧ Nat.Prime x10 ∧ ∃ (x11 : Fin (6 : ℕ) → ℕ), x6 = x9 + x10 + ∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ)) ∧ (↑(∑ x12 : Fin (6 : ℕ), (2 : ℕ) ^ (x11 x12 + (1 : ℕ))) : ℝ) ≤ (↑x6 : ℝ) ^ x1 := by
  intro x1 h1 _ h3
  linarith
