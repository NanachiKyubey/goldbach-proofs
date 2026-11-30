import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Task35ddf64841fa73709ee305aa`

Small-range truncation of the minor-truncation route: the outer quantifier of the cut
statement is `∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → …`, so the two hypotheses on the real
exponent `x1` are contradictory and the remaining conditions hold vacuously, for every
threshold `x4` and every even `x5`.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task35ddf64841fa73709ee305aa :
    ∀ x1 ≤ (0 : ℝ), (0 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (0 : ℕ) < {x8 ∈ (Finset.range (x5 + (1 : ℕ))).product (Fintype.piFinset fun (x8 : Fin (6 : ℕ)) => Finset.range (x5 + (1 : ℕ))) | Nat.Prime x8.1 ∧ Nat.Prime (x5 - (x8.1 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ)))) ∧ (↑(∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1}.card := by
  intro x1 hle hgt
  linarith
