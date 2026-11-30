import Mathlib

/-!
Refutation of the statement of L-goldbach-cut-53b13d4e0347296c08faba87.

Statement: `∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → ∃ (x3 : ℕ), Nat.Prime x3 ∧ Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x3)`.

Take `x1 = 1`, which satisfies `1 ≤ x1`.  Then `2 * 1 ^ 6 = 2`, and the witness `x3` would
have to be a prime with `2 - x3` prime in `ℕ` (truncated subtraction).  `Nat.Prime x3` forces
`2 ≤ x3`, so `2 - x3 = 0`, and `0` is not prime.  Hence no witness exists and the statement as
written is false.  (The mathematical content intended by the route, Goldbach for `2 * n ^ 6`,
needs at least `n ≥ 2`; and even then it is a hard open-type problem, but as written the
statement is simply refuted at `n = 1`.)
-/

theorem refutation :
    ¬ (∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → ∃ (x3 : ℕ), Nat.Prime x3 ∧
        Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x3)) := by
  intro h
  obtain ⟨x3, hp, hq⟩ := h 1 le_rfl
  have hval : (2 : ℕ) * (1 : ℕ) ^ (6 : ℕ) = 2 := by norm_num
  rw [hval] at hq
  have hle : (2 : ℕ) ≤ x3 := hp.two_le
  have hzero : (2 : ℕ) - x3 = 0 := by omega
  rw [hzero] at hq
  exact Nat.not_prime_zero hq

theorem Conjectures.Cuts.Refutea689106f0b6fe2ec9e4d89ec : ¬ (∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → ∃ (x3 : ℕ), Nat.Prime x3 ∧ Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x3)) := by
  first
  | exact refutation
