import Goldbach.SieveRange4MeanAuxSigns
import Goldbach.SieveRange4MeanAuxHarmonic
import Goldbach.SieveRange4MeanAuxMarked
import Goldbach.SieveRange4MeanAuxClassesD

/-!
# Stage 4 of Theorem B, module M: the physical weight at `θ = 1/7`

The deliverables of module M, for the frozen physical weight `sr4W` of `SieveRange4Defs`:

* `sr4_signs_of` (module M1): support, the bound `14000 log X`, the value `log X` on primes, and
  nonpositivity on composites. Inputs: `sr4_table_bounds`, `sr4_sign_certificate`.
* `sr4_prime_harmonic_of` (module M2): distinct-prime boxes converge to the iterated box integrals
  (leaves continuous on `[2/5, 1]`), and every moving cell-boundary window carries vanishing
  reciprocal prime mass. No inputs.
* `sr4_marked_mean_of` (module M2): the normalized mass converges to the clipped limit `sr4Limit`.
  Inputs: `sr4_rough_count`, `sr3_delay`. The exact eligibility `d ^ 1001 ≤ n ^ 572` is handled by
  the leaf sandwich of `SieveRange4MeanAuxLimit` (ramps of width `δ` at the level `s = 3/7`, the
  transition zone having box integral `O(δ)`).
* `sr4_mean_of` (module M2): eventually `x / 10000 ≤ mass`. Inputs: `sr4_rough_count`,
  `sr3_delay`, `sr4_mean_certificate`.
* `sr4_classes_of` (module M1): uniform residue classes through `X^(1/30)` with error
  `X^(1 - θ/2 + ε)`. No inputs.

The hypothesis `DirichletLZerosOnLine` enters only through the frozen interface premises.
-/

namespace Goldbach

example : sr4_table_bounds → sr4_sign_certificate → sr4_signs := sr4_signs_of
example : sr4_prime_harmonic := sr4_prime_harmonic_of
example : sr4_rough_count → sr3_delay → sr4_marked_mean := sr4_marked_mean_of
example : sr4_rough_count → sr3_delay → sr4_mean_certificate → sr4_mean := sr4_mean_of
example : sr4_classes := sr4_classes_of

end Goldbach
