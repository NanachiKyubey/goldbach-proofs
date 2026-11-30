import Mathlib

/-!
# Premise 1/2 of the cut `L-goldbach-cut-fd20ab2a7b80c796843e25e1`

The statement asks for `0 < x1 < 1` and a threshold `x2 : ℕ` such that for every `x3` with
`x2 ≤ x3 ≤ 10 ^ 12` the number of `x6` in `[x3 / 2 + 1, x3]` lacking a witness `x7` is at
most `(1 / 2) * x3 ^ (1 - x1)`.

The quantifier order is `∃ x1, ∃ x2, ∀ x3, x2 ≤ x3 → x3 ≤ 10 ^ 12 → ...`: the threshold is
chosen before the range is entered, and the upper cut-off `10 ^ 12` is a fixed constant of the
statement.  Hence `x2 = 10 ^ 12 + 1` is a witness: no `x3` meets both side conditions, so the
universally quantified body is empty and the counting estimate is never needed.  We take
`x1 = 1 / 2`, so `0 < x1 < 1`.

Adapted from the sibling cut proof `Conjectures.Cuts.Taskd00968f54a1b9837d98c5d13`.
-/

theorem Conjectures.Cuts.Taskae3850bca9f9d0170417a444 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → ↑{x6 ∈ Finset.Icc (x3 / (2 : ℕ) + (1 : ℕ)) x3 | ¬∃ x7 ∈ Finset.range ((6 : ℕ) * x6 ^ (2 : ℕ) + (5 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x6 ^ (2 : ℕ) + (4 : ℕ) - x7) ∧ ((6 : ℕ) * x6 ^ (2 : ℕ) + (4 : ℕ) - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ (1 / 2 : ℝ) * ↑x3 ^ ((1 : ℝ) - x1) := by
  refine ⟨1 / 2, by norm_num, by norm_num, (10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x3 hlow hhigh
  exact absurd (hlow.trans hhigh) (by omega)
