import Mathlib

/-!
# `Conjectures.Cuts.Taskc9289ec5c87f6cefc176d31d`

Premise 2/2 of a cut of `L-goldbach-cut-18e1257e2e2d6413c6f218e9`.

The premise and the conclusion of the implication are the same proposition up to
alpha-renaming of the bound variables (`x2, x3, x4, x5` in the premise versus
`x3, x4, x5, x6` in the conclusion, with the same bound-variable order and the
same shapes of `Nat.Prime`, `≤`, the `Fin 5` family and the sum of powers of two).
The only difference is the order of the two primes: the premise gives
`Prime x2 ∧ Prime x3 ∧ x2 ≤ x3`, while the conclusion wants `Prime x3 ∧ Prime x4 ∧ x4 ≤ x3`,
so the two witnesses are swapped and `Nat.add_comm` reorders the sum.  The power-of-two
family and its `Fin 5` sum are reused verbatim.
-/

theorem Conjectures.Cuts.Taskc9289ec5c87f6cefc176d31d :
    ∀ (x1 : ℕ), (∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 ≤ x3 ∧ ∃ (x4 : Fin (5 : ℕ) → ℕ), x1 = x2 + x3 + ∑ x5 : Fin (5 : ℕ), (2 : ℕ) ^ (x4 x5 + (1 : ℕ))) → ∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ x4 ≤ x3 ∧ ∃ (x5 : Fin (5 : ℕ) → ℕ), x1 = x3 + x4 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5 x6 + (1 : ℕ)) :=
  fun _ h =>
    let ⟨x2, x3, hp2, hp3, hle, x4, heq⟩ := h
    ⟨x3, x2, hp3, hp2, hle, x4,
      heq.trans (congrArg (fun t => t + ∑ x5 : Fin (5 : ℕ), (2 : ℕ) ^ (x4 x5 + (1 : ℕ)))
        (Nat.add_comm x2 x3))⟩
