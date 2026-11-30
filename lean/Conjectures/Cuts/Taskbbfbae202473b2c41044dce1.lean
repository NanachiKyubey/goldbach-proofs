import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Taskbbfbae202473b2c41044dce1`

Small-range truncation of the minor-truncation route: there is a threshold beyond which
every even `x2 ≤ 1000` is a sum of two primes `x6`, `x7` and five powers `2 ^ (k + 1)`.

The quantified statement is `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ 1000 → Even x2 → …`, so the
largest admissible threshold is `x1 = 1000`; then `x1 ≤ x2 ≤ 1000` pins `x2` to the single
value `1000`, and the hypothesis `Even x2` is not needed.  That one case is settled by the
certificate

`1000 = 3 + 5 + (2 ^ 9 + 2 ^ 8 + 2 ^ 7 + 2 ^ 6 + 2 ^ 5)`

i.e. `x6 = 3`, `x7 = 5` (both prime) and `x8 = ![8, 7, 6, 5, 4]`.
Self-contained: Mathlib only.  Adapted from the sibling cut proofs
`Conjectures.Cuts.Task45be0baec954fe3d5dcf2313` and
`Conjectures.Cuts.Task1c9940a9a71e7613ac9c5632`.
-/

theorem Conjectures.Cuts.Taskbbfbae202473b2c41044dce1 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)) := by
  refine ⟨1000, ?_⟩
  intro x2 hx1 hx2 _
  have hx : x2 = 1000 := by omega
  subst hx
  refine ⟨3, 5, by norm_num, by norm_num, ![8, 7, 6, 5, 4], ?_⟩
  rw [Fin.sum_univ_five]
  norm_num
