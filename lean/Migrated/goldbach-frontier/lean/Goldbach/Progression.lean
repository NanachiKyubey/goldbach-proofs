import Goldbach.ProgressionAuxRational
import Goldbach.ProgressionAuxLower

/-!
# Exceptions on arithmetic progressions

The moving-window variance implies bounds of order
`H^(2/3) log(2X)^B` for prime-pair exceptions, uniformly in the progression step.
The proof uses the truncated divisor model on each row and finite Parseval for the
folded pair count.
-/

namespace Goldbach

/-- Few failures of Goldbach representation on an arbitrary arithmetic progression. -/
theorem progressionSumBound_of (hV : MovingWindowBound) : ProgressionSumBound :=
  Progression.count_of .sum hV Progression.model_rational_bound
    Progression.model_energy_bound (Progression.model_pair_lower_bound .sum)

/-- Few failures of prime-difference representation on an arbitrary arithmetic progression. -/
theorem progressionDiffBound_of (hV : MovingWindowBound) : ProgressionDiffBound :=
  Progression.count_of .difference hV Progression.model_rational_bound
    Progression.model_energy_bound (Progression.model_pair_lower_bound .difference)

end Goldbach
