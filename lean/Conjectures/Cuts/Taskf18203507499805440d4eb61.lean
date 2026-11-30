import Mathlib

/-!
# `Conjectures.Cuts.Taskf18203507499805440d4eb61`

Premise 1/2 of a cut of `L-goldbach-cut-528fb99164e38a830c317a16` (route `minor-truncation`,
program `correlation`).

The statement is `∃ x1 : ℕ, ∀ x2 : ℕ, x1 ≤ x2 → 10 ^ 12 < x2 → x2 ≤ 4 * 10 ^ 18 → Even x2 →
3 ∣ x2 → …`, so the threshold is chosen existentially *before* the bounded range
`x2 ≤ 4000000000000000000` is fixed.  Taking `x1 = 4000000000000000001` leaves no `x2` with
`x1 ≤ x2 ≤ 4000000000000000000`, and the implication is vacuously true.  None of the
Goldbach-type content (the two primes `x8`, `x9` and the five binary sub-powers
`2 ^ (x10 i + 1)`) is ever needed.

Self-contained: Mathlib only.  Same reduction-by-vacuity as the sibling cut proofs
`Conjectures.Cuts.Taskbda4c9002e3953e1faf5e9fc` and `Conjectures.Cuts.Task19f13556602d88c674bec49e`.
-/

theorem Conjectures.Cuts.Taskf18203507499805440d4eb61 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (10 : ℕ) ^ (12 : ℕ) < x2 → x2 ≤ (4000000000000000000 : ℕ) → Even x2 → (3 : ℕ) ∣ x2 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (5 : ℕ) → ℕ), x2 = x8 + x9 + ∑ x11 : Fin (5 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) := by
  refine ⟨(4000000000000000000 : ℕ) + 1, ?_⟩
  intro x2 h1 h2 h3
  omega
