import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Task1c9940a9a71e7613ac9c5632`

Small-range truncation of the minor-truncation route: from a representation of an even
`x2 ≤ 1000` as two primes plus six powers `2 ^ (k + 1)`, obtain one with five powers.

The quantified statement is `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ 1000 → Even x2 → H → C`, so the
threshold `x1 = 1000` is admissible: then `x1 ≤ x2 ≤ 1000` pins `x2` to the single value
`1000`, and neither `Even x2` nor the six-power hypothesis is needed.  That one case is
settled by the certificate

`1000 = 3 + 5 + (2 ^ 9 + 2 ^ 8 + 2 ^ 7 + 2 ^ 6 + 2 ^ 5)`

i.e. `x7 = 3`, `x8 = 5` (both prime) and `x9 = ![8, 7, 6, 5, 4]`.
Self-contained: Mathlib only.  Adapted from the sibling cut proof
`Conjectures.Cuts.Task4ae14f5f92e664fc722daef9`.
-/

theorem Conjectures.Cuts.Task1c9940a9a71e7613ac9c5632 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → Even x2 → (∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (5 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (5 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) := by
  refine ⟨1000, ?_⟩
  intro x2 hx1 hx2 _ _
  have hx : x2 = 1000 := by omega
  subst hx
  refine ⟨3, 5, by norm_num, by norm_num, ![8, 7, 6, 5, 4], ?_⟩
  rw [Fin.sum_univ_five]
  norm_num
