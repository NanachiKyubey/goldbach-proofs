import Mathlib

/-!
# Cut premise 1/2 of `L-quadratic-primes-cut-8fb691eb3b7bdcf0ed4f8ae3`

The premise fixes `x1 = 21` and asks for `x4 > 21`, `x4 ≤ x5 ≤ 2 * x4`, a prime `x6` dividing
`x5 ^ 2 + 1` with `x4 ^ 13231 < x6 ^ 10000`.

Witness: `x4 = 22`, `x5 = 24`, `x6 = 577`.  Indeed `24 ^ 2 + 1 = 577` is prime (so it divides
itself), `22 < 24 ≤ 44 = 2 * 22`, and `22 ^ 13231 < 577 ^ 10000` follows from
`13231 ≤ 20000`, `22 ^ 20000 = (22 ^ 2) ^ 10000` and `22 ^ 2 = 484 < 577`.
-/

namespace Conjectures.Cuts.Taske5cd0f1e71e3e799f61e401b_aux

/-- `24 ^ 2 + 1 = 577`, which is prime. -/
theorem dvd : (577 : ℕ) ∣ (24 : ℕ) ^ (2 : ℕ) + (1 : ℕ) := by
  norm_num

theorem prime : Nat.Prime 577 := by
  norm_num

/-- `22 ^ 13231 < 577 ^ 10000`, since `13231 ≤ 20000`, `22 ^ 20000 = (22 ^ 2) ^ 10000` and
`22 ^ 2 = 484 < 577`. -/
theorem pow_lt : (22 : ℕ) ^ (13231 : ℕ) < (577 : ℕ) ^ (10000 : ℕ) := by
  have h1 : (22 : ℕ) ^ (13231 : ℕ) ≤ (22 : ℕ) ^ (20000 : ℕ) :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : (22 : ℕ) ^ (20000 : ℕ) = ((22 : ℕ) ^ (2 : ℕ)) ^ (10000 : ℕ) := by
    rw [show (20000 : ℕ) = 2 * 10000 by norm_num, pow_mul]
  have h3 : ((22 : ℕ) ^ (2 : ℕ)) ^ (10000 : ℕ) < (577 : ℕ) ^ (10000 : ℕ) :=
    Nat.pow_lt_pow_left (by norm_num) (by norm_num)
  exact lt_of_le_of_lt h1 (by rw [h2]; exact h3)

end Conjectures.Cuts.Taske5cd0f1e71e3e799f61e401b_aux

theorem Conjectures.Cuts.Taske5cd0f1e71e3e799f61e401b :
    ∀ (x1 : ℕ), (20 : ℕ) < x1 → x1 = (21 : ℕ) → ∃ (x4 : ℕ) (x5 : ℕ) (x6 : ℕ), x1 < x4 ∧ x4 ≤ x5 ∧ x5 ≤ (2 : ℕ) * x4 ∧ Nat.Prime x6 ∧ x6 ∣ x5 ^ (2 : ℕ) + (1 : ℕ) ∧ x4 ^ (13231 : ℕ) < x6 ^ (10000 : ℕ) := by
  intro x1 _ hx1
  subst hx1
  refine ⟨22, 24, 577, by norm_num, by norm_num, by norm_num,
    Conjectures.Cuts.Taske5cd0f1e71e3e799f61e401b_aux.prime,
    Conjectures.Cuts.Taske5cd0f1e71e3e799f61e401b_aux.dvd,
    Conjectures.Cuts.Taske5cd0f1e71e3e799f61e401b_aux.pow_lt⟩
