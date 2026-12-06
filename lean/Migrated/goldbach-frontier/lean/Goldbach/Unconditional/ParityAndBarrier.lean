import Goldbach.Parity
import Goldbach.ParityTowerExt
import Goldbach.Barrier
import Goldbach.Barrier2

/-!
# Unconditional elementary theorems: 2-adic parity tower and dilution barriers

These 14 theorems do not depend on GRH or any certificate data; they are proved directly from
Mathlib and re-exported here under `Goldbach.Unconditional` alongside the GRH-discharged theorems.
-/

namespace Goldbach.Unconditional

open Goldbach.Parity

/-! ## Parity tower -/

theorem parity_pair_count_of : Goldbach.Parity.parity_pair_count :=
  Goldbach.Parity.parity_pair_count_of

theorem parity_two_shapes_of : Goldbach.Parity.parity_two_shapes :=
  Goldbach.Parity.parity_two_shapes_of

theorem parity_two_p_of : Goldbach.Parity.parity_two_p :=
  Goldbach.Parity.parity_two_p_of

theorem parity_two_pq_of : Goldbach.Parity.parity_two_pq :=
  Goldbach.Parity.parity_two_pq_of

theorem parity_tower_of : Goldbach.Parity.parity_tower :=
  Goldbach.Parity.parity_tower_of

theorem jacobiOdd : Goldbach.Parity.JacobiOdd :=
  Goldbach.Parity.jacobiOdd

/-! ## Parity tower extension -/

theorem parity_pair_count_valuation {M : ℕ} (hM : M % 8 = 7) :
    padicValNat 2 (pairCount (2 * M)) + 3 = padicValNat 2 (ArithmeticFunction.sigma 1 M) :=
  Goldbach.Parity.pairCount_valuation hM

theorem parity_rho_odd_iff_prime_pow_sq {a : ℕ} (ha : a % 8 = 3) :
    rho a % 2 = 1 ↔ PrimePowSq a :=
  Goldbach.Parity.rho_odd_iff_primePowSq ha

theorem parity_shape_pair_count_mod_two {N : ℕ} (hN : N % 16 = 14) :
    shapePairCount N % 2 = (ArithmeticFunction.sigma 1 (N / 2) / 8) % 2 :=
  Goldbach.Parity.shapePairCount_mod_two hN

theorem parity_prime_double_counts {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7) :
    pairCount (2 * p) = (p + 1) / 8 ∧ shapePairCount (2 * p) % 2 = 1 :=
  Goldbach.Parity.prime_double_counts hp hp16

theorem parity_prime_double_split_shapes {p : ℕ} (hp : p.Prime) (hp16 : p % 16 = 7) :
    ∃ a b : ℕ, a + b = 2 * p ∧ a % 16 = 3 ∧ b % 16 = 11 ∧
      (∃ q k m : ℕ, q.Prime ∧ q % 8 = 3 ∧ Nat.Coprime q m ∧ a = q ^ (4 * k + 1) * m ^ 2) ∧
      (∃ r l n : ℕ, r.Prime ∧ r % 8 = 3 ∧ Nat.Coprime r n ∧ b = r ^ (4 * l + 1) * n ^ 2) :=
  Goldbach.Parity.prime_double_split_shapes hp hp16

/-! ## Dilution barriers -/

theorem dilution_barrier : Goldbach.BarrierStatement :=
  Goldbach.dilution_barrier

theorem dilution_barrier_grh : Goldbach.BarrierGRHStatement :=
  Goldbach.dilution_barrier_grh

theorem dilution_barrier_exact : Goldbach.Barrier2Statement :=
  Goldbach.dilution_barrier_exact

end Goldbach.Unconditional
