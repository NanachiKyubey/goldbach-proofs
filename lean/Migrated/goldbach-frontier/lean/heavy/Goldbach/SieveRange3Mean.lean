import Goldbach.SieveRange3MeanAuxSigns
import Goldbach.SieveRange3MeanAuxHarmonic
import Goldbach.SieveRange3MeanAuxMarked
import Goldbach.SieveRange3MeanAuxClassesD

/-!
# Stage 3 of Theorem B, module M: the physical weight

The five deliverables of module M, for the frozen physical weight `sr3W` of
`SieveRange3Defs`:

* `sr3_signs_of`: support, the bound `14000 log X`, the value `log X` on primes, and
  nonpositivity on composites. Inputs: `sr3_table_bounds`, `sr3_sign_certificate`.
* `sr3_prime_harmonic_of`: distinct-prime boxes converge to the iterated box integrals, and
  every moving cell-boundary window carries vanishing reciprocal prime mass. No inputs.
* `sr3_marked_mean_of`: the normalized mass converges to `sr3Limit`.
  Inputs: `sr3_rough_count`, `sr3_delay`.
* `sr3_mean_of`: eventually `x/10000 ≤ mass`. Inputs: `sr3_rough_count`, `sr3_delay`,
  `sr3_mean_certificate`.
* `sr3_classes_of`: uniform residue classes through `X^(1/30)` with error
  `X^(1 - θ/2 + ε)`. No inputs.

The hypothesis `DirichletLZerosOnLine` enters only through the frozen interface premises.
-/

namespace Goldbach

example : sr3_table_bounds → sr3_sign_certificate → sr3_signs := sr3_signs_of
example : sr3_prime_harmonic := sr3_prime_harmonic_of
example : sr3_rough_count → sr3_delay → sr3_marked_mean := sr3_marked_mean_of
example : sr3_rough_count → sr3_delay → sr3_mean_certificate → sr3_mean := sr3_mean_of
example : sr3_classes := sr3_classes_of

end Goldbach
