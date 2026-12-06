import Goldbach.ParityTwoAdic
import Goldbach.ParityJacobi
import Goldbach.ParityRho

/-!
# Exact pair counts and the 2-adic tower: the five frozen statements, proved

`Goldbach/ParityDefs.lean` (frozen) states `parity_pair_count`, `parity_two_shapes`, `parity_two_p`,
`parity_two_pq`, `parity_tower`.  They are proved here with no hypothesis:

* Jacobi's four-square count for odd numbers (`jacobiOdd`, `ParityJacobi`): a Hecke recursion for the
  Lipschitz quaternions of norm `m` at an odd prime, from a matrix model mod `p` (`ParityQuat*`);
* the divisor formula for `y² + 2x²` (`rhoFormula`, `ParityRho`): the same trick in `ℤ[√-2]` (`ParityBin`);
* the combinatorial and 2-adic parts (`ParityAux`, `ParityTwoAdic`).
-/

namespace Goldbach.Parity

theorem parity_pair_count_of : parity_pair_count := parity_pair_count_of_jacobi jacobiOdd

theorem parity_two_shapes_of : parity_two_shapes := parity_two_shapes_of_inputs jacobiOdd rhoFormula

theorem parity_two_p_of : parity_two_p := parity_two_p_of_inputs jacobiOdd rhoFormula

theorem parity_two_pq_of : parity_two_pq := parity_two_pq_of_inputs jacobiOdd rhoFormula

theorem parity_tower_of : parity_tower := parity_tower_of_inputs jacobiOdd rhoFormula

end Goldbach.Parity
