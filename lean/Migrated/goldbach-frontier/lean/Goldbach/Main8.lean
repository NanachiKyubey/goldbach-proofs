import Goldbach.Main2
import Goldbach.ProgressionSqrt

/-!
# Goldbach.Main8: the square-root row estimates under GRH

Under the Riemann hypothesis for Dirichlet L-functions (`DirichletLZerosOnLine`):

* every arithmetic progression of `H` integers, with any step, contains at most
  `C √H (log 2X)^B` even numbers of `[X, 2X]` that are not sums of two primes
  (`goldbach_progression_sum_sqrt`), and likewise for differences `q − p` with `q ≤ 4X`;
* every set `A` of exceptional indices on such a progression has additive energy at least
  `|A|⁴ / (C √H (log 2X)^B)` (`goldbach_row_sum_energy`, `goldbach_row_diff_energy`).

-/

namespace Goldbach

/-- Square-root bound for sum-exceptions on a progression, uniformly in the step. -/
theorem goldbach_progression_sum_sqrt (H : DirichletLZerosOnLine) : ProgressionSumBoundSqrt :=
  progressionSumBoundSqrt_of (movingWindowBound H)

/-- Square-root bound for difference-exceptions on a progression, uniformly in the step. -/
theorem goldbach_progression_diff_sqrt (H : DirichletLZerosOnLine) : ProgressionDiffBoundSqrt :=
  progressionDiffBoundSqrt_of (movingWindowBound H)

/-- Local energy inequality for sum-exceptions on a progression. -/
theorem goldbach_row_sum_energy (H : DirichletLZerosOnLine) : RowSumEnergyBound :=
  rowSumEnergyBound_of (movingWindowBound H)

/-- Local energy inequality for difference-exceptions on a progression. -/
theorem goldbach_row_diff_energy (H : DirichletLZerosOnLine) : RowDiffEnergyBound :=
  rowDiffEnergyBound_of (movingWindowBound H)

end Goldbach
