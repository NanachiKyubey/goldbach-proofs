import Goldbach.Linnik5AssemblyAuxQuant
import Goldbach.LinnikRegion
import Goldbach.LinnikDeviation
import Goldbach.LinnikWindows
import Goldbach.LinnikMass
import Goldbach.LinnikConstants

/-!
# Module 5H: five powers of two, signed expansion, prime powers, margin and the two targets

Deliverables (namespace `Goldbach`). The only hypotheses are the K = 5 interfaces
`lk5_height` (5Q), `lk5_pair_energy` (5P), `lk5_selberg_pair_bound` (5S) and
`lk5_signed_series` (5T). The K = 4 statements `lk_cutoff`, `lk_outside_mass`, `lk_twin`,
`lk_order_sum` and `lk_arithmetic` are discharged here from their kernel-checked proofs.
`JTPairBound` is not assumed anywhere; `DirichletLZerosOnLine` enters only through the
premises of the interfaces themselves.

* `lk5_expansion_of : lk5_expansion`                                (Linnik5AssemblyAuxExpansion)
* `lk5_model_main_of : lk5_model_main`                              (Linnik5AssemblyAuxModel)
* `lk5_mixed_of : lk5_mixed`                                        (Linnik5AssemblyAuxModel)
* `lk5_centered_cost_of (lk5_height) : lk5_centered_cost`           (Linnik5AssemblyAuxCentered)
* `lk5_prime_powers_of : lk5_prime_powers`                          (Linnik5AssemblyAuxCounts)
* `lk5_margin_of : lk5_margin`                                      (Linnik5AssemblyAuxMargin)
* `lk5_quantitative_of (…) : lk5_quantitative`                      (Linnik5AssemblyAuxQuant)
* `lk5_target_of (…) : lk5_target`                                  (Linnik5AssemblyAuxCounts)
-/

namespace Goldbach

open Linnik Linnik5

/-- The K = 4 spectral estimate outside the kernel region, discharged from its proof. -/
theorem Lk5H.outside_mass : lk_outside_mass :=
  lk_outside_mass_of lk_bad_measure_of lk_cutoff_of
    (lk_row_majorant_of lk_region_of lk_cutoff_of lk_block_deviation_of)

/-- The signed model contribution for five powers. -/
theorem lk5_model_main_of : lk5_model_main :=
  Lk5H.model_main_of_inputs lk_arithmetic_of lk_cutoff_of

/-- The centered cost: `height5` on `D_λ` and the GRH mass bound outside it. -/
theorem lk5_centered_cost_of (hheight : lk5_height) : lk5_centered_cost :=
  Lk5H.centered_cost_of_inputs hheight Lk5H.outside_mass

/-- The normalized five-power margin exceeds `1/2`. -/
theorem lk5_margin_of : lk5_margin :=
  Lk5H.margin_of_constants lk_twin_of lk_order_sum_of

/-- The weighted five-power count: the asymptotic coefficient `margin5` with arbitrary loss and
the explicit lower bound `N ℓ⁵ / 2` for large even `N`. -/
theorem lk5_quantitative_of (hheight : lk5_height) (hpair : lk5_pair_energy)
    (hsel : lk5_selberg_pair_bound) (hseries : lk5_signed_series) : lk5_quantitative :=
  Lk5H.quantitative_of_inputs hheight hpair hsel hseries lk_cutoff_of Lk5H.outside_mass
    lk_twin_of lk_order_sum_of lk_arithmetic_of

/-- Every sufficiently large even `N` is `p + q + 2^ν₁ + ⋯ + 2^ν₅` with `1 ≤ νᵢ`. -/
theorem lk5_target_of (hheight : lk5_height) (hpair : lk5_pair_energy)
    (hsel : lk5_selberg_pair_bound) (hseries : lk5_signed_series) : lk5_target :=
  Lk5H.target_of_quantitative (lk5_quantitative_of hheight hpair hsel hseries) lk_cutoff_of

end Goldbach
