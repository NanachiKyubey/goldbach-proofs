import Mathlib

/-!
# Premise 1/2 of the cut `L-goldbach-cut-077956e37329beac7e64ae49`

The statement asks for `0 < x1 < 1`, `x2 > 0` and a threshold `x3 : ℕ` such that for every
`x4` with `x3 ≤ x4 ≤ 10 ^ 12` the exception count in `[x4, x4 + x4 / 2]` is at most
`x2 * x4 ^ (1 - x1)`.

The quantifier order is `∃ x3, ∀ x4, x3 ≤ x4 → x4 ≤ 10 ^ 12 → ...`: the threshold is chosen
*before* the range is entered, and the upper cut-off `10 ^ 12` is a fixed constant of the
statement.  Hence `x3 = 10 ^ 12 + 1` is a witness, and no `x4` meets both side conditions, so
the universally quantified body is empty and the inequality holds for every `x4` of the
statement's range.  We take `x1 = 1 / 2` (so `0 < x1 < 1`) and `x2 = 1`.
-/

theorem Conjectures.Cuts.Task5a261659de12d18524db942a :
    ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → x4 ≤ (10 : ℕ) ^ (12 : ℕ) → ↑{x7 ∈ Finset.Icc x4 (x4 + x4 / (2 : ℕ)) | x7 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), (Nat.Prime x8 ∧ (x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x7 - x8) ∧ (x7 - x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ x8 ^ (3 : ℕ) ≤ x7 ^ (2 : ℕ) ∧ x7 ≤ x8 ^ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) := by
  refine ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, (10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x4 hlow hhigh
  exact absurd (hlow.trans hhigh) (by omega)
