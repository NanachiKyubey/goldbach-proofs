import Mathlib

/-!
Refutation of `L-goldbach-cut-30c3de8b8c42990aae17ee3f`.

The statement is false: take `x1 = 4` and `x3 = 1`.  The hypotheses hold
(`Even 4`, `1 ≤ 1`, `(2 ^ 1) ^ 2 = 4 ≤ 4`), but then
`x1 - 2 ^ x3 - x6 = 2 - x6`, and `Nat.Prime x6` forces `2 ≤ x6`, so the
second component is `0`, which is not prime.  No witness exists, so the
existential conclusion fails; in particular the balanced inequalities never
come into play.  This is the unique failing configuration: the only
`(x1, x3)` with `x1` even, `1 ≤ x3`, `4 ^ x3 ≤ x1` and `x1 - 2 ^ x3 = 2` is
`(4, 1)`, since `4 ^ x3 ≤ 2 ^ x3 + 2` forces `x3 = 1`.
-/

theorem statement_false :
    ¬ (∀ (x1 : ℕ), Even x1 → ∀ (x3 : ℕ), (1 : ℕ) ≤ x3 → ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x1 → ∃ (x6 : ℕ), Nat.Prime x6 ∧ Nat.Prime (x1 - (2 : ℕ) ^ x3 - x6) ∧ x6 + (x1 - (2 : ℕ) ^ x3 - x6) ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x1 - (2 : ℕ) ^ x3 - x6))) := by
  intro h
  have h4 : Even (4 : ℕ) := ⟨2, rfl⟩
  have hpow : ((2 : ℕ) ^ (1 : ℕ)) ^ (2 : ℕ) ≤ (4 : ℕ) := by decide
  obtain ⟨x6, hp, hq, _⟩ := h 4 h4 1 (le_refl 1) hpow
  have h2 : 2 ≤ x6 := hp.two_le
  have hz : (4 : ℕ) - (2 : ℕ) ^ (1 : ℕ) - x6 = 0 := by omega
  rw [hz] at hq
  exact Nat.not_prime_zero hq

theorem Conjectures.Cuts.Refuted80a6a6b1a44e2e02012c0c8 : ¬ (∀ (x1 : ℕ), Even x1 → ∀ (x3 : ℕ), (1 : ℕ) ≤ x3 → ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x1 → ∃ (x6 : ℕ), Nat.Prime x6 ∧ Nat.Prime (x1 - (2 : ℕ) ^ x3 - x6) ∧ x6 + (x1 - (2 : ℕ) ^ x3 - x6) ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x1 - (2 : ℕ) ^ x3 - x6))) := by
  first
  | exact statement_false
