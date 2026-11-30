import Mathlib

/-!
# The cut premise `L-twin-primes-cut-1eedde30bb8fd1ae20097b23` is false

The premise asks for
`x1 / (log x1)^2 ≤ #{p ∈ (x1, 2·x1] : p and p+2 prime}` for every odd `x1 ≥ 3`.

That is a lower bound with constant 1 on the twin-prime count in a dyadic window
(the Hardy–Littlewood prediction is `2·C₂·x/(log x)^2 ≈ 1.32·x/(log x)^2`, so the
constant 1 would be admissible asymptotically — the statement is a strong form of the
twin-prime conjecture), but the statement is quantified over ALL odd `x1 ≥ 3`, and it
already fails at `x1 = 5`: the window `(5, 10]` contains no twin prime pair
(`7 + 2 = 9` is not prime), so the count is `0`, while `5/(log 5)^2 ≈ 1.93 > 0`.

It also fails at `x1 = 3` (count 1 vs `3/(log 3)^2 ≈ 2.49`), `7`, `11`, `13`, …

We record the exact negation below, as a proof that the quantified statement is false.
-/

namespace Refute1eedde30

/-- The window `(5, 10]` contains no prime `p` with `p + 2` prime: `7 + 2 = 9`. -/
theorem card_five :
    {x4 ∈ Finset.Ioc (5 : ℕ) ((2 : ℕ) * 5) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card = 0 := by
  decide

theorem not_le_at_five :
    ¬ ((5 : ℝ) / Real.log (5 : ℝ) ^ (2 : ℕ) ≤
        (({x4 ∈ Finset.Ioc (5 : ℕ) ((2 : ℕ) * 5) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card : ℕ) : ℝ)) := by
  have hcard : (({x4 ∈ Finset.Ioc (5 : ℕ) ((2 : ℕ) * 5) |
      Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card : ℕ) : ℝ) = 0 := by
    rw [card_five]; norm_num
  rw [hcard]
  have hlog : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 < (5 : ℝ) / Real.log (5 : ℝ) ^ (2 : ℕ) := by positivity
  linarith

/-- The quantified statement of the cut premise is false. -/
theorem not_statement :
    ¬ (∀ (x1 : ℕ), Odd x1 → (3 : ℕ) ≤ x1 →
        ↑x1 / Real.log ↑x1 ^ (2 : ℕ) ≤
          ↑{x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  intro h
  exact not_le_at_five (h 5 (by decide) (by decide))

end Refute1eedde30

open Refute1eedde30 in
theorem Conjectures.Cuts.Refuteb8b3fd8c86c4e7682f5ff31a : ¬ (∀ (x1 : ℕ), Odd x1 → (3 : ℕ) ≤ x1 → ↑x1 / Real.log ↑x1 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  first
  | exact Refute1eedde30.not_statement
  | exact Refute1eedde30.not_le_at_five
  | exact Refute1eedde30.card_five
