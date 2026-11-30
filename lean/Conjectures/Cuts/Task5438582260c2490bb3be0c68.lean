import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Task5438582260c2490bb3be0c68`

Small-range truncation: there is a threshold beyond which every even `x2 ≤ 14` is a sum
`x6 + x7` of two primes (with `x7 ≤ x6`) plus five powers `2 ^ (k + 1)`.

Take the threshold `x1 = 14`.  Then `x1 ≤ x2 ≤ 14` forces `x2 = 14`, and the single
remaining case is settled by the certificate `x6 = x7 = 2`, `x8 = fun _ => 0`:
`14 = 2 + 2 + 5 · 2 ^ (0 + 1)`.  The hypothesis `Even x2` is not needed.
-/

theorem Conjectures.Cuts.Task5438582260c2490bb3be0c68 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (14 : ℕ) → Even x2 →
      ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧
        ∃ (x8 : Fin (5 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (5 : ℕ),
          (2 : ℕ) ^ (x8 x9 + (1 : ℕ)) ∧ x7 ≤ x6 := by
  refine ⟨14, ?_⟩
  intro x2 hx1 hx2 _
  have hx : x2 = 14 := by omega
  subst hx
  refine ⟨2, 2, Nat.prime_two, Nat.prime_two, fun _ => 0, ?_, le_rfl⟩
  simp
