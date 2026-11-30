import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Task4ae14f5f92e664fc722daef9`

Small-range truncation of the minor-truncation route: there is a threshold beyond which
every even `x2 ≤ 1000` is a sum of two primes `x7 ≤ x6` and six powers `2 ^ (k + 1)`.

The quantified statement is `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ 1000 → Even x2 → …`, so the
largest admissible threshold is `x1 = 1000`; then `x1 ≤ x2 ≤ 1000` pins `x2` to the single
value `1000`, and the hypothesis `Even x2` is not needed.  That one case is settled by the
certificate

`1000 = 3 + 3 + (2 ^ 9 + 2 ^ 8 + 2 ^ 7 + 2 ^ 6 + 2 ^ 5 + 2 ^ 1)`

i.e. `x6 = 3`, `x7 = 3` (both prime, `3 ≤ 3`) and `x8 = ![8, 7, 6, 5, 4, 0]`.
Self-contained: Mathlib only.  Adapted from the sibling cut proofs
`Conjectures.Cuts.Task45be0baec954fe3d5dcf2313` and
`Conjectures.Cuts.Task1c405a96491c809e92640064`.
-/

theorem Conjectures.Cuts.Task4ae14f5f92e664fc722daef9 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)) ∧ x7 ≤ x6 := by
  refine ⟨1000, ?_⟩
  intro x2 hx1 hx2 _
  have hx : x2 = 1000 := by omega
  subst hx
  refine ⟨3, 3, by norm_num, by norm_num, ![8, 7, 6, 5, 4, 0], ?_, by norm_num⟩
  rw [Fin.sum_univ_six]
  norm_num
