import GRHCompact
import Goldbach.CanonicalStatements
import Goldbach.CanonicalStatements2
import Goldbach.CanonicalStatements3
import Goldbach.CanonicalStatements4
import Goldbach.CanonicalStatements5
import Goldbach.CanonicalStatements6
import Goldbach.CanonicalStatements7

/-!
# The key results, restated in Mathlib's vocabulary, with no hypotheses

`Goldbach.Canonical.*` (the modules `Goldbach.CanonicalStatements*`) restate the key results with every
project definition expanded, so that each statement can be read with Mathlib alone. Those modules do
not import the proof of the Riemann hypothesis for Dirichlet `L`-functions and take it as an explicit
argument `H : DirichletLZerosOnLine`. This module applies them to the theorem `LFunction_eq_zero_re`
from `Main`.

Each statement below is written `type_of% (…)`: it is, by construction, the statement of the
corresponding theorem of `Goldbach.Canonical` with the argument `H` removed. Read the statements
there. They are not written out a second time here because this file imports the GRH proof, whose
library declares a classical decidability instance globally, so a statement elaborated here could
carry different (propositionally equal) instances than the same text elaborated there.
-/

namespace Goldbach.Unconditional.Canonical

open GoldbachBridge.GRHTransfer

/-- `Goldbach.Canonical.goldbach_exceptional_classical_29_225` (in `Goldbach.CanonicalStatements`) with GRH discharged. -/
theorem goldbach_exceptional_classical_29_225 : type_of% (Goldbach.Canonical.goldbach_exceptional_classical_29_225 LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_exceptional_classical_29_225 LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_exceptional_double_sieve6` (in `Goldbach.CanonicalStatements`) with GRH discharged. -/
theorem goldbach_exceptional_double_sieve6 : type_of% (Goldbach.Canonical.goldbach_exceptional_double_sieve6 LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_exceptional_double_sieve6 LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_energy_twenty_nine_225ths` (in `Goldbach.CanonicalStatements`) with GRH discharged. -/
theorem goldbach_energy_twenty_nine_225ths : type_of% (Goldbach.Canonical.goldbach_energy_twenty_nine_225ths LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_energy_twenty_nine_225ths LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_energy_two_twenty_nine_225ths` (in `Goldbach.CanonicalStatements`) with GRH discharged. -/
theorem goldbach_energy_two_twenty_nine_225ths : type_of% (Goldbach.Canonical.goldbach_energy_two_twenty_nine_225ths LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_energy_two_twenty_nine_225ths LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_small_energy_twenty_nine_225ths` (in `Goldbach.CanonicalStatements`) with GRH discharged. -/
theorem goldbach_small_energy_twenty_nine_225ths : type_of% (Goldbach.Canonical.goldbach_small_energy_twenty_nine_225ths LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_small_energy_twenty_nine_225ths LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_few_pairs_eighty_three_641sts` (in `Goldbach.CanonicalStatements`) with GRH discharged. -/
theorem goldbach_few_pairs_eighty_three_641sts : type_of% (Goldbach.Canonical.goldbach_few_pairs_eighty_three_641sts LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_few_pairs_eighty_three_641sts LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_many_representations_third` (in `Goldbach.CanonicalStatements`) with GRH discharged. -/
theorem goldbach_many_representations_third : type_of% (Goldbach.Canonical.goldbach_many_representations_third LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_many_representations_third LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_asymptotic_third` (in `Goldbach.CanonicalStatements`) with GRH discharged. -/
theorem goldbach_asymptotic_third : type_of% (Goldbach.Canonical.goldbach_asymptotic_third LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_asymptotic_third LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_exceptional_double_sieve7_19_150` (in `Goldbach.CanonicalStatements2`) with GRH discharged. -/
theorem goldbach_exceptional_double_sieve7_19_150 : type_of% (Goldbach.Canonical.goldbach_exceptional_double_sieve7_19_150 LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_exceptional_double_sieve7_19_150 LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_exceptional_classical_19_150` (in `Goldbach.CanonicalStatements2`) with GRH discharged. -/
theorem goldbach_exceptional_classical_19_150 : type_of% (Goldbach.Canonical.goldbach_exceptional_classical_19_150 LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_exceptional_classical_19_150 LFunction_eq_zero_re

/-- `Goldbach.Canonical.linnik_four_powers_grh` (in `Goldbach.CanonicalStatements3`) with GRH discharged. -/
theorem linnik_four_powers_grh : type_of% (Goldbach.Canonical.linnik_four_powers_grh LFunction_eq_zero_re) :=
  Goldbach.Canonical.linnik_four_powers_grh LFunction_eq_zero_re

/-- `Goldbach.Canonical.linnik_five_powers` (in `Goldbach.CanonicalStatements3`) with GRH discharged. -/
theorem linnik_five_powers : type_of% (Goldbach.Canonical.linnik_five_powers LFunction_eq_zero_re) :=
  Goldbach.Canonical.linnik_five_powers LFunction_eq_zero_re

/-- `Goldbach.Canonical.linnik_four_powers_grh_weighted` (in `Goldbach.CanonicalStatements3`) with GRH discharged. -/
theorem linnik_four_powers_grh_weighted : type_of% (Goldbach.Canonical.linnik_four_powers_grh_weighted LFunction_eq_zero_re) :=
  Goldbach.Canonical.linnik_four_powers_grh_weighted LFunction_eq_zero_re

/-- `Goldbach.Canonical.linnik_five_powers_weighted` (in `Goldbach.CanonicalStatements3`) with GRH discharged. -/
theorem linnik_five_powers_weighted : type_of% (Goldbach.Canonical.linnik_five_powers_weighted LFunction_eq_zero_re) :=
  Goldbach.Canonical.linnik_five_powers_weighted LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_short_interval_log_square` (in `Goldbach.CanonicalStatements4`) with GRH discharged. -/
theorem goldbach_short_interval_log_square : type_of% (Goldbach.Canonical.goldbach_short_interval_log_square LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_short_interval_log_square LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_short_interval_count` (in `Goldbach.CanonicalStatements4`) with GRH discharged. -/
theorem goldbach_short_interval_count : type_of% (Goldbach.Canonical.goldbach_short_interval_count LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_short_interval_count LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_short_interval_positive_proportion` (in `Goldbach.CanonicalStatements4`) with GRH discharged. -/
theorem goldbach_short_interval_positive_proportion : type_of% (Goldbach.Canonical.goldbach_short_interval_positive_proportion LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_short_interval_positive_proportion LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_window_density` (in `Goldbach.CanonicalStatements4`) with GRH discharged. -/
theorem goldbach_window_density : type_of% (Goldbach.Canonical.goldbach_window_density LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_window_density LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_semiprime_exceptional` (in `Goldbach.CanonicalStatements4`) with GRH discharged. -/
theorem goldbach_semiprime_exceptional : type_of% (Goldbach.Canonical.goldbach_semiprime_exceptional LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_semiprime_exceptional LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_semiprime_exceptional_interval` (in `Goldbach.CanonicalStatements4`) with GRH discharged. -/
theorem goldbach_semiprime_exceptional_interval : type_of% (Goldbach.Canonical.goldbach_semiprime_exceptional_interval LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_semiprime_exceptional_interval LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_semiprime_small_factor` (in `Goldbach.CanonicalStatements4`) with GRH discharged. -/
theorem goldbach_semiprime_small_factor : type_of% (Goldbach.Canonical.goldbach_semiprime_small_factor LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_semiprime_small_factor LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_digit_restricted` (in `Goldbach.CanonicalStatements4`) with GRH discharged. -/
theorem goldbach_digit_restricted : type_of% (Goldbach.Canonical.goldbach_digit_restricted LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_digit_restricted LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_digit_restricted_count` (in `Goldbach.CanonicalStatements4`) with GRH discharged. -/
theorem goldbach_digit_restricted_count : type_of% (Goldbach.Canonical.goldbach_digit_restricted_count LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_digit_restricted_count LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_exceptional_half` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_exceptional_half : type_of% (Goldbach.Canonical.goldbach_exceptional_half LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_exceptional_half LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_diffAt_exceptional_half` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_diffAt_exceptional_half : type_of% (Goldbach.Canonical.goldbach_diffAt_exceptional_half LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_diffAt_exceptional_half LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_diff_exceptional_half_range` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_diff_exceptional_half_range : type_of% (Goldbach.Canonical.goldbach_diff_exceptional_half_range LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_diff_exceptional_half_range LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_diff_exceptional_half` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_diff_exceptional_half : type_of% (Goldbach.Canonical.goldbach_diff_exceptional_half LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_diff_exceptional_half LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_signed_exceptional_half` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_signed_exceptional_half : type_of% (Goldbach.Canonical.goldbach_signed_exceptional_half LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_signed_exceptional_half LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_grh` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_grh : type_of% (Goldbach.Canonical.goldbach_subroot_grh LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_grh LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_diff_grh` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_diff_grh : type_of% (Goldbach.Canonical.goldbach_subroot_diff_grh LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_diff_grh LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_both_grh` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_both_grh : type_of% (Goldbach.Canonical.goldbach_subroot_both_grh LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_both_grh LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_sixth` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_sixth : type_of% (Goldbach.Canonical.goldbach_subroot_sixth LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_sixth LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_diff_sixth` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_diff_sixth : type_of% (Goldbach.Canonical.goldbach_subroot_diff_sixth LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_diff_sixth LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_both_sixth` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_both_sixth : type_of% (Goldbach.Canonical.goldbach_subroot_both_sixth LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_both_sixth LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_fifth` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_fifth : type_of% (Goldbach.Canonical.goldbach_subroot_fifth LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_fifth LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_diff_fifth` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_diff_fifth : type_of% (Goldbach.Canonical.goldbach_subroot_diff_fifth LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_diff_fifth LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_both_fifth` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_both_fifth : type_of% (Goldbach.Canonical.goldbach_subroot_both_fifth LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_both_fifth LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_quarter` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_quarter : type_of% (Goldbach.Canonical.goldbach_subroot_quarter LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_quarter LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_diff_quarter` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_diff_quarter : type_of% (Goldbach.Canonical.goldbach_subroot_diff_quarter LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_diff_quarter LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_subroot_both_quarter` (in `Goldbach.CanonicalStatements5`) with GRH discharged. -/
theorem goldbach_subroot_both_quarter : type_of% (Goldbach.Canonical.goldbach_subroot_both_quarter LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_subroot_both_quarter LFunction_eq_zero_re

/-- `Goldbach.Canonical.three_primes_of_large_odd` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem three_primes_of_large_odd : type_of% (Goldbach.Canonical.three_primes_of_large_odd LFunction_eq_zero_re) :=
  Goldbach.Canonical.three_primes_of_large_odd LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_third_summand` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_third_summand : type_of% (Goldbach.Canonical.goldbach_third_summand LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_third_summand LFunction_eq_zero_re

/-- `Goldbach.Canonical.two_primes_and_kth_power` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem two_primes_and_kth_power : type_of% (Goldbach.Canonical.two_primes_and_kth_power LFunction_eq_zero_re) :=
  Goldbach.Canonical.two_primes_and_kth_power LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_three_primes` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_three_primes : type_of% (Goldbach.Canonical.goldbach_three_primes LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_three_primes LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_four_primes` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_four_primes : type_of% (Goldbach.Canonical.goldbach_four_primes LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_four_primes LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_progression_contains_sum` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_progression_contains_sum : type_of% (Goldbach.Canonical.goldbach_progression_contains_sum LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_progression_contains_sum LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_progression_contains_diff` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_progression_contains_diff : type_of% (Goldbach.Canonical.goldbach_progression_contains_diff LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_progression_contains_diff LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_nearby_both` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_nearby_both : type_of% (Goldbach.Canonical.goldbach_nearby_both LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_nearby_both LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_plus_two_squares` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_plus_two_squares : type_of% (Goldbach.Canonical.goldbach_plus_two_squares LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_plus_two_squares LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_plus_two_squares_diff` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_plus_two_squares_diff : type_of% (Goldbach.Canonical.goldbach_plus_two_squares_diff LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_plus_two_squares_diff LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_plus_two_squares_both` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_plus_two_squares_both : type_of% (Goldbach.Canonical.goldbach_plus_two_squares_both LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_plus_two_squares_both LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_progression_sum` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_progression_sum : type_of% (Goldbach.Canonical.goldbach_progression_sum LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_progression_sum LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_progression_diff` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_progression_diff : type_of% (Goldbach.Canonical.goldbach_progression_diff LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_progression_diff LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_progression_sum_sqrt` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_progression_sum_sqrt : type_of% (Goldbach.Canonical.goldbach_progression_sum_sqrt LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_progression_sum_sqrt LFunction_eq_zero_re

/-- `Goldbach.Canonical.goldbach_progression_diff_sqrt` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem goldbach_progression_diff_sqrt : type_of% (Goldbach.Canonical.goldbach_progression_diff_sqrt LFunction_eq_zero_re) :=
  Goldbach.Canonical.goldbach_progression_diff_sqrt LFunction_eq_zero_re

/-- `Goldbach.Canonical.dual_family_exceptional` (in `Goldbach.CanonicalStatements6`) with GRH discharged. -/
theorem dual_family_exceptional : type_of% (Goldbach.Canonical.dual_family_exceptional LFunction_eq_zero_re) :=
  Goldbach.Canonical.dual_family_exceptional LFunction_eq_zero_re

/-- `Goldbach.Canonical.propA_decomposition` (in `Goldbach.CanonicalStatements7`) with GRH discharged. -/
theorem propA_decomposition : type_of% (Goldbach.Canonical.propA_decomposition LFunction_eq_zero_re) :=
  Goldbach.Canonical.propA_decomposition LFunction_eq_zero_re

/-- `Goldbach.Canonical.propA_goldbach_of_W1` (in `Goldbach.CanonicalStatements7`) with GRH discharged. -/
theorem propA_goldbach_of_W1 : type_of% (Goldbach.Canonical.propA_goldbach_of_W1 LFunction_eq_zero_re) :=
  Goldbach.Canonical.propA_goldbach_of_W1 LFunction_eq_zero_re

end Goldbach.Unconditional.Canonical
