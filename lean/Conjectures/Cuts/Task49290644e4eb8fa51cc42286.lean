import Mathlib

/-!
# Cut premise 1/2 of `L-quadratic-primes-cut-1bc8c252bca91015637b9c75`

The premise fixes `x1 = 21` and asks for one `x4 > 21` together with a prime `x5` dividing
`x4 ^ 2 + 1` and satisfying `x4 ^ 1323 < x5 ^ 1000`, i.e. `x5 > x4 ^ 1.323`.

Witness: `x4 = 22`, `x5 = 97`.  Indeed `22 ^ 2 + 1 = 485 = 5 * 97`, `97` is prime, and
`22 ^ 1323 < 97 ^ 1000` follows from `22 ^ 4 = 234256 < 912673 = 97 ^ 3` together with
`22 ^ 3 = 10648 < 97 ^ 10`, using `1323 = 4 * 330 + 3` and `1000 = 3 * 330 + 10`.
-/

namespace Conjectures.Cuts.Task49290644e4eb8fa51cc42286_aux

/-- `22 ^ 1323 < 97 ^ 1000`. -/
theorem pow_lt : (22 : ℕ) ^ (1323 : ℕ) < 97 ^ (1000 : ℕ) := by
  have h1 : (22 : ℕ) ^ (4 : ℕ) < 97 ^ (3 : ℕ) := by norm_num
  have h2 : (22 : ℕ) ^ (3 : ℕ) < 97 ^ (10 : ℕ) := by norm_num
  have e1 : (22 : ℕ) ^ (1323 : ℕ) = ((22 : ℕ) ^ (4 : ℕ)) ^ (330 : ℕ) * (22 : ℕ) ^ (3 : ℕ) := by
    rw [← pow_mul, ← pow_add]
  have e2 : (97 : ℕ) ^ (1000 : ℕ) = (97 ^ (3 : ℕ)) ^ (330 : ℕ) * 97 ^ (10 : ℕ) := by
    rw [← pow_mul, ← pow_add]
  rw [e1, e2]
  have h3 : ((22 : ℕ) ^ (4 : ℕ)) ^ (330 : ℕ) ≤ (97 ^ (3 : ℕ)) ^ (330 : ℕ) :=
    Nat.pow_le_pow_left (le_of_lt h1) _
  exact Nat.mul_lt_mul_of_le_of_lt h3 h2 (by positivity)

/-- `97` divides `22 ^ 2 + 1 = 485`. -/
theorem dvd : (97 : ℕ) ∣ (22 : ℕ) ^ (2 : ℕ) + (1 : ℕ) := by norm_num

end Conjectures.Cuts.Task49290644e4eb8fa51cc42286_aux

theorem Conjectures.Cuts.Task49290644e4eb8fa51cc42286 :
    ∀ (x1 : ℕ), (20 : ℕ) < x1 → x1 = (21 : ℕ) → ∃ (x4 : ℕ) (x5 : ℕ), x1 < x4 ∧ Nat.Prime x5 ∧ x5 ∣ x4 ^ (2 : ℕ) + (1 : ℕ) ∧ x4 ^ (1323 : ℕ) < x5 ^ (1000 : ℕ) := by
  intro x1 _ hx1
  subst hx1
  refine ⟨22, 97, by norm_num, by norm_num,
    Conjectures.Cuts.Task49290644e4eb8fa51cc42286_aux.dvd,
    Conjectures.Cuts.Task49290644e4eb8fa51cc42286_aux.pow_lt⟩
