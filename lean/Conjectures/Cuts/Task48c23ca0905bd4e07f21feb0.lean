import Mathlib

/-!
# Cut premise 1/2 of `L-quadratic-primes-cut-d8efe15f45b389c36dba618c`

Adapted from the accepted sibling cut `L-quadratic-primes-cut-49290644e4eb8fa51cc42286`
(same single small witness method).

The premise fixes `x1 = 21` and asks for `x4 > x1 + 1 = 22` together with a prime `x5` dividing
`x4 ^ 2 + 1` and satisfying `x4 ^ 1323 < x5 ^ 1000`.

Witness: `x4 = 24`, `x5 = 577`.  Indeed `24 ^ 2 + 1 = 577` is prime (so it divides itself), and
`24 ^ 1323 < 577 ^ 1000` follows from `1323 ≤ 2000`, `24 ^ 2000 = (24 ^ 2) ^ 1000` and
`24 ^ 2 = 576 < 577`.
-/

namespace Conjectures.Cuts.Task48c23ca0905bd4e07f21feb0_aux

/-- `577` is prime. -/
theorem prime : Nat.Prime 577 := by
  norm_num

/-- `577` divides `24 ^ 2 + 1 = 577`. -/
theorem dvd : (577 : ℕ) ∣ (24 : ℕ) ^ (2 : ℕ) + (1 : ℕ) := by
  norm_num

/-- `24 ^ 1323 < 577 ^ 1000`, since `1323 ≤ 2000`, `24 ^ 2000 = (24 ^ 2) ^ 1000` and
`24 ^ 2 = 576 < 577`. -/
theorem pow_lt : (24 : ℕ) ^ (1323 : ℕ) < (577 : ℕ) ^ (1000 : ℕ) := by
  have h1 : (24 : ℕ) ^ (1323 : ℕ) ≤ (24 : ℕ) ^ (2000 : ℕ) :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : (24 : ℕ) ^ (2000 : ℕ) = ((24 : ℕ) ^ (2 : ℕ)) ^ (1000 : ℕ) := by
    rw [show (2000 : ℕ) = 2 * 1000 by norm_num, pow_mul]
  have h3 : ((24 : ℕ) ^ (2 : ℕ)) ^ (1000 : ℕ) < (577 : ℕ) ^ (1000 : ℕ) :=
    Nat.pow_lt_pow_left (by norm_num) (by norm_num)
  exact lt_of_le_of_lt h1 (by rw [h2]; exact h3)

end Conjectures.Cuts.Task48c23ca0905bd4e07f21feb0_aux

theorem Conjectures.Cuts.Task48c23ca0905bd4e07f21feb0 :
    ∀ (x1 : ℕ), (20 : ℕ) < x1 → x1 = (21 : ℕ) → ∃ (x4 : ℕ) (x5 : ℕ), x1 + (1 : ℕ) < x4 ∧ Nat.Prime x5 ∧ x5 ∣ x4 ^ (2 : ℕ) + (1 : ℕ) ∧ x4 ^ (1323 : ℕ) < x5 ^ (1000 : ℕ) := by
  intro x1 _ hx1
  subst hx1
  refine ⟨24, 577, by norm_num,
    Conjectures.Cuts.Task48c23ca0905bd4e07f21feb0_aux.prime,
    Conjectures.Cuts.Task48c23ca0905bd4e07f21feb0_aux.dvd,
    Conjectures.Cuts.Task48c23ca0905bd4e07f21feb0_aux.pow_lt⟩
