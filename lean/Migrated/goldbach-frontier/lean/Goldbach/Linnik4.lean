import Goldbach.Linnik4Assembly
import Goldbach.Linnik4CW
import Goldbach.Linnik4Majorant
import Goldbach.Linnik4Series
import Goldbach.LinnikConstants
import Goldbach.LinnikDeviation

/-!
# Two primes and four powers of 2 from GRH alone (assembly)

`Goldbach.linnik_four_powers_grh`: under `DirichletLZerosOnLine` alone, every sufficiently large even `N` is
`p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄`. The earlier `Goldbach.linnik_four_powers` needed the extra hypothesis
`JTPairBound`; here the pair bound is the class-restricted Selberg bound of module 4S and the gap is closed by the
residue-weighted design and the certified majorant (modules 4C, 4M).
-/

namespace Goldbach

/-- The certified region: modules 4C (transfer certificates) and 4M (majorant) for the facet list of 4M. -/
theorem lk4_certificate_of : lk4_certificate :=
  ⟨Linnik4.facets, Linnik4.facets_pos, Linnik4.facets_swap, Linnik4.CW.lk4_cw_of, Linnik4.lk4_majorant_of⟩

/-- Quantitative form: the weighted signed count and the explicit lower bound for weighted prime pairs. -/
theorem linnik_four_powers_grh_weighted : lk4_quantitative :=
  lk4_quantitative_of lk_cutoff_of lk_twin_of lk_order_sum_of lk_arithmetic_of lk4_certificate_of
    (lk4_signed_series_of lk_cutoff_of lk_arithmetic_of lk_order_sum_of)

/-- Every sufficiently large even `N` is a sum of two primes and four powers of 2, under GRH for Dirichlet
`L`-functions alone. -/
theorem linnik_four_powers_grh (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
        p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄ = N :=
  lk4_target_of lk_cutoff_of lk_twin_of lk_order_sum_of lk_arithmetic_of lk4_certificate_of
    (lk4_signed_series_of lk_cutoff_of lk_arithmetic_of lk_order_sum_of) H

end Goldbach
