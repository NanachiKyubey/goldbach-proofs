import Mathlib

/-!
# L-goldbach-cut-bd5f1709b71692c7d29a81f6

Premise 1/2 of the cut of L-goldbach-cut-1bb7e8435b68257f2fe7182e.

The statement is `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ 10^12 → …`.  The bound on `x2` is an
upper bound of the quantified range, and `x1` is existentially quantified with no upper
constraint, so the witness `x1 = 10^12 + 1` makes the two range hypotheses `x1 ≤ x2` and
`x2 ≤ 10^12` contradictory for every `x2`; the remaining hypotheses are never reached.
This is the same vacuous-witness route as the accepted cut proof
`Conjectures.Cuts.Taskc510a135cd1fe119c4656dd6`.
-/

theorem Conjectures.Cuts.Taskbd5f1709b71692c7d29a81f6 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (10 : ℕ) ^ (12 : ℕ) → x2 % (24 : ℕ) = (6 : ℕ) → ∃ (x6 : ℕ), (x6 = x2 - (2 : ℕ) ∨ x6 = x2 ∨ x6 = x2 + (2 : ℕ)) ∧ ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ x2 / (3 : ℕ) ≤ x7 ∧ x7 ≤ (2 : ℕ) * x2 / (3 : ℕ) ∧ x7 + x8 = x6 := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, fun x2 hx1 hx2 _ => ?_⟩
  omega
