import Goldbach.Linnik5SieveMass
import Goldbach.Linnik5Selberg
import Goldbach.Linnik5Height
import Goldbach.Linnik5Pairs
import Goldbach.Linnik5Series
import Goldbach.Linnik5Assembly

/-!
# Two primes and five powers of two from GRH alone

Assembly of the six K = 5 modules proved against `Goldbach.Linnik5Defs`. The sieve input that
the four-power theorem takes as the hypothesis `JTPairBound` is here proved from GRH: a Selberg
Λ² sieve with one prime in progressions gives `PairBound 8` (module 5S). The only hypothesis is
`DirichletLZerosOnLine`.
-/

namespace Goldbach

/-- The four K = 5 interfaces consumed by the assembly, discharged from their proofs. -/
theorem lk5_inputs :
    lk5_height ∧ lk5_pair_energy ∧ lk5_selberg_pair_bound ∧ lk5_signed_series :=
  ⟨lk5_height_of,
    lk5_pair_energy_of lk_cutoff_of lk_order_sum_of lk_arithmetic_of,
    lk5_selberg_pair_bound_of lk5_mass_lower_of lk5_mass_split_of,
    lk5_signed_series_of lk_cutoff_of lk_arithmetic_of lk_order_sum_of⟩

/-- Under GRH, the log-weighted ordered count of representations
`N = p + q + 2^ν₁ + ⋯ + 2^ν₅` (`1 ≤ νᵢ ≤ ℓ`) is eventually at least `N ℓ⁵ / 2`. -/
theorem linnik_five_powers_weighted : lk5_quantitative := by
  obtain ⟨hH, hP, hS, hT⟩ := lk5_inputs
  exact lk5_quantitative_of hH hP hS hT

/-- Under GRH for Dirichlet L-functions, every sufficiently large even `N` is a sum of two
primes and exactly five powers of two with positive exponents. -/
theorem linnik_five_powers : DirichletLZerosOnLine → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∃ p q ν₁ ν₂ ν₃ ν₄ ν₅ : ℕ, p.Prime ∧ q.Prime ∧
      1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧ 1 ≤ ν₅ ∧
      p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄ + 2^ν₅ = N := by
  obtain ⟨hH, hP, hS, hT⟩ := lk5_inputs
  exact lk5_target_of hH hP hS hT

end Goldbach
