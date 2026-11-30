import Mathlib

/-!
# `Conjectures.Cuts.Taskd77668728da6f79ffe6e233b`

Premise of a cut of the route `minor-truncation` (program `correlation`).

The statement is `∃ x1 : ℕ, ∀ x2 : ℕ, x1 ≤ x2 → Even x2 → x2 ≤ 1000000 → x2 ≡ 2 [MOD 4] → …`,
so the threshold is chosen existentially *before* the bounded range `x2 ≤ 1000000` is fixed.
Taking `x1 = 1000001` leaves no `x2` with `x1 ≤ x2 ≤ 1000000`, and the implication is vacuously
true.  None of the Goldbach-type content (the two primes `x7`, `x8` and the five binary
sub-powers `2 ^ (x9 i + 1)`) is ever needed.

Self-contained: Mathlib only.  Same reduction-by-vacuity as the sibling cut proofs
`Conjectures.Cuts.Taskf18203507499805440d4eb61` and `Conjectures.Cuts.Taskbda4c9002e3953e1faf5e9fc`.
-/

theorem Conjectures.Cuts.Taskd77668728da6f79ffe6e233b :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ (1000000 : ℕ) → (∃ (x6 : ℕ), x2 = (4 : ℕ) * x6 + (2 : ℕ)) → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (5 : ℕ) → ℕ), x2 = x7 + x8 + ∑ x10 : Fin (5 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) := by
  refine ⟨(1000000 : ℕ) + 1, ?_⟩
  intro x2 h1 h2 h3
  omega
