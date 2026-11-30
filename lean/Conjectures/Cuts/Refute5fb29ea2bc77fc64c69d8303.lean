import Mathlib

/-!
Refutation of `L-goldbach-cut-556e8dde82f014eb433d8153`.

The claimed statement is
`∀ x1, 16 ≤ x1 → ∃ x3, 2 ≤ x3 ∧ (2 ^ x3) ^ 2 ≤ x1 ∧ x3 ≤ x1 ∧ ∃ x4 ≤ x1 + 2 - 2 ^ x3, Prime x4 ∧ Prime (x1 + 2 - 2 ^ x3 - x4)`.

Take `x1 = 19`.  Then `(2 ^ x3) ^ 2 ≤ 19` with `x3 ≥ 2` forces `x3 = 2` (since `x3 ≥ 3` gives
`(2 ^ x3) ^ 2 ≥ 64 > 19`), and the shifted target is `19 + 2 - 4 = 17`.  The existential over `x4`
asks for `17 = x4 + (17 - x4)` with both summands prime; `17` is odd, so one summand would have to
be `2`, but `17 - 2 = 15` is not prime.  Hence no witness exists.
-/

theorem refutes_556e8dde82f014eb433d8153 :
    ¬ (∀ (x1 : ℕ), (16 : ℕ) ≤ x1 → ∃ (x3 : ℕ), (2 : ℕ) ≤ x3 ∧ ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x1 ∧ x3 ≤ x1 ∧ ∃ x4 ≤ x1 + (2 : ℕ) - (2 : ℕ) ^ x3, Nat.Prime x4 ∧ Nat.Prime (x1 + (2 : ℕ) - (2 : ℕ) ^ x3 - x4)) := by
  intro h
  obtain ⟨x3, hx3ge, hx3pow, _, x4, hx4le, hp1, hp2⟩ := h 19 (by norm_num)
  -- `x3 = 2`
  have hx3 : x3 = 2 := by
    by_contra hne
    have h3 : 3 ≤ x3 := by omega
    have hpow : (64 : ℕ) ≤ ((2 : ℕ) ^ x3) ^ (2 : ℕ) := by
      calc (64 : ℕ) = ((2 : ℕ) ^ 3) ^ (2 : ℕ) := by norm_num
        _ ≤ ((2 : ℕ) ^ x3) ^ (2 : ℕ) := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) h3) 2
    omega
  subst hx3
  -- the shifted target is 17
  have htarget : (19 : ℕ) + 2 - (2 : ℕ) ^ 2 = 17 := by norm_num
  rw [htarget] at hx4le hp2
  -- `x4` is prime and `≤ 17`, and `17 - x4` is prime
  have hp1' : Nat.Prime x4 := hp1
  have hp2' : Nat.Prime (17 - x4) := hp2
  have hle : x4 ≤ 17 := hx4le
  have hcases : x4 = 2 ∨ x4 = 3 ∨ x4 = 5 ∨ x4 = 7 ∨ x4 = 11 ∨ x4 = 13 ∨ x4 = 17 ∨ x4 = 0 ∨ x4 = 1 ∨ x4 = 4 ∨ x4 = 6 ∨ x4 = 8 ∨ x4 = 9 ∨ x4 = 10 ∨ x4 = 12 ∨ x4 = 14 ∨ x4 = 15 ∨ x4 = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (first | exact Nat.not_prime_one (by simpa using hp1') | exact absurd hp1' (by decide) | exact absurd hp2' (by decide))

theorem Conjectures.Cuts.Refute5fb29ea2bc77fc64c69d8303 : ¬ (∀ (x1 : ℕ), (16 : ℕ) ≤ x1 → ∃ (x3 : ℕ), (2 : ℕ) ≤ x3 ∧ ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x1 ∧ x3 ≤ x1 ∧ ∃ x4 ≤ x1 + (2 : ℕ) - (2 : ℕ) ^ x3, Nat.Prime x4 ∧ Nat.Prime (x1 + (2 : ℕ) - (2 : ℕ) ^ x3 - x4)) := by
  first
  | exact refutes_556e8dde82f014eb433d8153
