import Goldbach.Main6
import Goldbach.SubrootQuarterFifth
import Goldbach.SubrootQuarterCover

/-! Under the Dirichlet GRH hypothesis, the dyadic exceptional counts for sums,
differences of height `4X`, and their union satisfy the quarter-root endpoint. -/

namespace Goldbach
open scoped Classical

/-- The quarter-root saving for even integers in `[X,2X]` that are not sums of two primes. -/
theorem goldbach_subroot_quarter (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) :=
  SubrootQuarter.sum_bound (by decide) SubrootQuarter.covered_quarter H

/-- The quarter-root saving for prime differences with the larger prime at most `4X`. -/
theorem goldbach_subroot_diff_quarter (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) :=
  SubrootQuarter.diff_bound (by decide) SubrootQuarter.covered_quarter H

/-- The quarter-root saving for even integers missing at least one representation. -/
theorem goldbach_subroot_both_quarter (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X ∪ diffFailuresAt X).card : ℝ) ≤
        C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) :=
  SubrootQuarter.union_bound (A := sumFailures) (B := diffFailuresAt)
    (goldbach_subroot_quarter H) (goldbach_subroot_diff_quarter H)

end Goldbach
