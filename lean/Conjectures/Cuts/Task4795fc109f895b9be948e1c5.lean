import Mathlib

/-!
# Cut `L-goldbach-cut-4795fc109f895b9be948e1c5`

Bookkeeping: a witness `p` with `2 * x2 ^ 6 - p` prime lies in `range (2 * x2 ^ 6 + 1)`,
because `Nat.Prime (2 * x2 ^ 6 - p)` forces `2 ≤ 2 * x2 ^ 6 - p` in `ℕ` (truncated
subtraction), hence `p ≤ 2 * x2 ^ 6`, i.e. `p < 2 * x2 ^ 6 + 1`.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task4795fc109f895b9be948e1c5 :
∀ (x1 : ℕ), (1 : ℕ) ≤ x1 → ∀ (x3 : ℕ), Nat.Prime x3 → Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x3) → x3 < (2 : ℕ) * x1 ^ (6 : ℕ) + (1 : ℕ) := by
  intro x1 _ x3 _ hp
  have h2 : 2 ≤ (2 : ℕ) * x1 ^ (6 : ℕ) - x3 := hp.two_le
  omega
