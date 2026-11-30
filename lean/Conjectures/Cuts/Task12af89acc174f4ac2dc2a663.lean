import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Task12af89acc174f4ac2dc2a663`

Small-range truncation of the minor-truncation route: there is a threshold beyond which
every even `x2` with `10 ^ 12 < x2 ≤ 2000000000000` is a sum of two primes and five
powers `2 ^ (k + 1)`.

The quantified statement is `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ 2000000000000 → …`, so the
largest admissible threshold is `x1 = 2000000000000`; then `x1 ≤ x2 ≤ 2000000000000`
pins `x2` to the single value `2000000000000`, which satisfies `10 ^ 12 < x2`.  That one
case is settled by the certificate

`2000000000000 = 89 + 1999999999901 + 5 · 2 ^ (0 + 1)`

with `89` prime and `1999999999901` prime; the latter is proved by a Lucas primality
certificate (`Mathlib.Tactic.Primality`), whose three witnesses are

* `1999999999901 - 1 = 2 ^ 2 · 5 ^ 2 · 7 · 97 · 193 · 152617`, primitive root `2`;
* `152617 - 1 = 2 ^ 4 · 3 · 6359`, primitive root `7`;
* `6359 - 1 = 2 · 11 · 17`, primitive root `13`;

every smaller prime factor is below `2 ^ 10` and is handled by `norm_num`.
Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task12af89acc174f4ac2dc2a663_aux

private theorem prime_1999999999901 : Nat.Prime 1999999999901 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 7, 97, 193, 152617] },
    .lucas { root := 7, primeFactors := [2, 3, 6359] },
    .lucas { root := 13, primeFactors := [2, 11, 17] }])

end Conjectures.Cuts.Task12af89acc174f4ac2dc2a663_aux

theorem Conjectures.Cuts.Task12af89acc174f4ac2dc2a663 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (2000000000000 : ℕ) → (10 : ℕ) ^ (12 : ℕ) < x2 →
      Even x2 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧
        ∃ (x9 : Fin (5 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (5 : ℕ),
          (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) := by
  refine ⟨2000000000000, ?_⟩
  intro x2 hx1 hx2 _ _
  have hx : x2 = 2000000000000 := by omega
  subst hx
  refine ⟨89, 1999999999901, by norm_num,
    Conjectures.Cuts.Task12af89acc174f4ac2dc2a663_aux.prime_1999999999901, fun _ => 0, ?_⟩
  rw [Fin.sum_univ_five]
  norm_num
