import Mathlib

/-!
Cut `L-goldbach-cut-2d3f4cb1fc98c037e04b89bf`: small range, threshold form.

Method (adapted from the fleet proof of the sibling cut `L-goldbach-cut-6e02852b704ca6b3e5364ab0`,
same statement shape).  The statement asks for real constants `x1` in `(0,1)`, `x2 > 0` and a natural
threshold `x3 >= 1` such that every `x4` with `x3 <= x4` and `x4 <= 10^6` satisfies the cardinality
comparison for the filtered finset of exceptional `x7`.  Choosing the threshold `x3 = 10^6 + 1`
makes the two range hypotheses `x3 <= x4` and `x4 <= 10^6` contradictory, so the universally quantified
implication holds vacuously and no number-theoretic input is needed.  The constants `x1 = 1/2` and
`x2 = 1` satisfy the side conditions; the filtered finset and the trivial count are never inspected.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task2d3f4cb1fc98c037e04b89bf_aux

end Conjectures.Cuts.Task2d3f4cb1fc98c037e04b89bf_aux

theorem Conjectures.Cuts.Task2d3f4cb1fc98c037e04b89bf :
    ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), (1 : ℕ) ≤ x3 ∧ ∀ (x4 : ℕ), x3 ≤ x4 → x4 ≤ (1000000 : ℕ) → ↑{x7 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | (1 : ℕ) ≤ x7 ∧ ¬∃ x8 ∈ Finset.range ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) + (1 : ℕ)), (Nat.Prime x8 ∧ (x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) - x8) ∧ ((6 : ℕ) * x7 ^ (3 : ℕ) + (4 : ℕ) - x8 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) := by
  refine ⟨(1 : ℝ) / 2, (1 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
  refine ⟨(1000000 : ℕ) + 1, by omega, ?_⟩
  intro x4 hx3 hx4
  omega
