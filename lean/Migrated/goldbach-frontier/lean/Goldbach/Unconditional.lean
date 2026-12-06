import GRHCompact
import Goldbach.Challenge
import Goldbach.Unconditional.Core
import Goldbach.Unconditional.DoubleSieve
import Goldbach.Unconditional.Companions
import Goldbach.Unconditional.ParityAndBarrier

/-!
# Unconditional Level-1 entry point

Imports the vendored compact GRH proof (`Main`) directly alongside all four submodules of
`Goldbach.Unconditional.*`, with no stand-in axiom anywhere. The theorem `all_level1_checked`
below type-checks that every one of the 113 Level-1 statements in `Goldbach.Challenge` is
proved definitionally by the corresponding theorem in `Goldbach.Unconditional`.

For the Level-2 `19/150` bound (conditional on `Goldbach.DS7.PublishedKloostermanBoundWith (1 / 2)`),
see `Goldbach.Published.Spectral150` (Dirichlet GRH discharged) and
`Goldbach.DoubleSieve7Data150Endpoint`.
-/

namespace Goldbach.Unconditional

/-- Conjunction of all 113 Level-1 statements in `Goldbach.Challenge`, verified against
the unconditional proofs in `Goldbach.Unconditional.*`. -/
theorem all_level1_checked :
    Goldbach.Challenge.goldbach_unconditional_classical_twenty_nine_225ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_quarter_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_third_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_asymptotic_third_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_many_representations_third_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_buchstab_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_third_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_semiprime_exceptional_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_semiprime_small_factor_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_semiprime_exceptional_interval_stmt ∧
    Goldbach.Challenge.linnik_five_powers_unconditional_stmt ∧
    Goldbach.Challenge.linnik_five_powers_weighted_unconditional_stmt ∧
    Goldbach.Challenge.propA_decomposition_unconditional_stmt ∧
    Goldbach.Challenge.propA_goldbach_of_W1_unconditional_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_double_sieve_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_two_fifteenths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_two_two_fifteenths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_exceptional_two_fifteenths_of_energy_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_small_energy_two_fifteenths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_eleven_84ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_eleven_84ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_two_eleven_84ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_exceptional_eleven_84ths_of_energy_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_small_energy_eleven_84ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_few_pairs_eleven_84ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_seventeen_131sts_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_two_seventeen_131sts_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_small_energy_seventeen_131sts_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_few_pairs_seventeen_131sts_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_eighty_three_641sts_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_two_eighty_three_641sts_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_small_energy_eighty_three_641sts_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_few_pairs_eighty_three_641sts_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_twenty_nine_225ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_twenty_nine_225ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_two_twenty_nine_225ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_small_energy_twenty_nine_225ths_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_digit_restricted_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_digit_restricted_count_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_short_interval_log_square_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_short_interval_count_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_short_interval_positive_proportion_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_window_density_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_iff_neg_one_mem_or_double_stmt ∧
    Goldbach.Challenge.dual_family_exceptional_unconditional_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_energy_two_third_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_exceptional_third_of_energy_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_exceptional_half_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_diffAt_exceptional_half_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_diff_exceptional_half_range_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_diff_exceptional_half_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_signed_exceptional_half_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_sum_exceptional_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_diff_exceptional_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_signed_exceptional_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_sum_exceptional_three_quarters_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_diff_exceptional_three_quarters_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_signed_exceptional_three_quarters_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_power_saving_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_power_saving_range_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_power_saving_third_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_diff_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_both_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_sixth_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_diff_sixth_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_both_sixth_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_fifth_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_diff_fifth_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_both_fifth_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_quarter_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_diff_quarter_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_subroot_both_quarter_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_sum_energy_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_diff_energy_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_small_energy_sets_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_progression_sum_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_progression_diff_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_progression_sum_sqrt_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_progression_diff_sqrt_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_row_sum_energy_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_row_diff_energy_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_progression_contains_sum_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_progression_contains_diff_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_nearby_both_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_three_primes_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_four_primes_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_plus_two_squares_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_plus_two_squares_diff_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_plus_two_squares_both_stmt ∧
    Goldbach.Challenge.linnik_four_powers_grh_unconditional_stmt ∧
    Goldbach.Challenge.linnik_four_powers_grh_weighted_unconditional_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_third_summand_stmt ∧
    Goldbach.Challenge.three_primes_unconditional_stmt ∧
    Goldbach.Challenge.two_primes_and_kth_power_unconditional_stmt ∧
    Goldbach.Challenge.goldbach_unconditional_moving_window_stmt ∧
    Goldbach.Challenge.charSumBound_unconditional_stmt ∧
    Goldbach.Challenge.majorArcBound_unconditional_stmt ∧
    Goldbach.Challenge.majorArcSqrtBound_log_sq_unconditional_stmt ∧
    Goldbach.Challenge.parity_pair_count_of_stmt ∧
    Goldbach.Challenge.parity_two_shapes_of_stmt ∧
    Goldbach.Challenge.parity_two_p_of_stmt ∧
    Goldbach.Challenge.parity_two_pq_of_stmt ∧
    Goldbach.Challenge.parity_tower_of_stmt ∧
    Goldbach.Challenge.jacobiOdd_stmt ∧
    Goldbach.Challenge.parity_pair_count_valuation_stmt ∧
    Goldbach.Challenge.parity_rho_odd_iff_prime_pow_sq_stmt ∧
    Goldbach.Challenge.parity_shape_pair_count_mod_two_stmt ∧
    Goldbach.Challenge.parity_prime_double_counts_stmt ∧
    Goldbach.Challenge.parity_prime_double_split_shapes_stmt ∧
    Goldbach.Challenge.dilution_barrier_stmt ∧
    Goldbach.Challenge.dilution_barrier_grh_stmt ∧
    Goldbach.Challenge.dilution_barrier_exact_stmt :=
  ⟨
    goldbach_unconditional_classical_twenty_nine_225ths,
    goldbach_unconditional_quarter,
    goldbach_unconditional_third,
    goldbach_unconditional_asymptotic_third,
    goldbach_unconditional_many_representations_third,
    goldbach_unconditional_buchstab,
    goldbach_unconditional_energy_third,
    goldbach_unconditional_semiprime_exceptional,
    goldbach_unconditional_semiprime_small_factor,
    goldbach_unconditional_semiprime_exceptional_interval,
    linnik_five_powers_unconditional,
    linnik_five_powers_weighted_unconditional,
    propA_decomposition_unconditional,
    propA_goldbach_of_W1_unconditional,
    goldbach_unconditional_double_sieve,
    goldbach_unconditional_energy_two_fifteenths,
    goldbach_unconditional_energy_two_two_fifteenths,
    goldbach_unconditional_exceptional_two_fifteenths_of_energy,
    goldbach_unconditional_small_energy_two_fifteenths,
    goldbach_unconditional_eleven_84ths,
    goldbach_unconditional_energy_eleven_84ths,
    goldbach_unconditional_energy_two_eleven_84ths,
    goldbach_unconditional_exceptional_eleven_84ths_of_energy,
    goldbach_unconditional_small_energy_eleven_84ths,
    goldbach_unconditional_few_pairs_eleven_84ths,
    goldbach_unconditional_seventeen_131sts,
    goldbach_unconditional_energy_two_seventeen_131sts,
    goldbach_unconditional_small_energy_seventeen_131sts,
    goldbach_unconditional_few_pairs_seventeen_131sts,
    goldbach_unconditional_eighty_three_641sts,
    goldbach_unconditional_energy_two_eighty_three_641sts,
    goldbach_unconditional_small_energy_eighty_three_641sts,
    goldbach_unconditional_few_pairs_eighty_three_641sts,
    goldbach_unconditional_twenty_nine_225ths,
    goldbach_unconditional_energy_twenty_nine_225ths,
    goldbach_unconditional_energy_two_twenty_nine_225ths,
    goldbach_unconditional_small_energy_twenty_nine_225ths,
    goldbach_unconditional_digit_restricted,
    goldbach_unconditional_digit_restricted_count,
    goldbach_unconditional_short_interval_log_square,
    goldbach_unconditional_short_interval_count,
    goldbach_unconditional_short_interval_positive_proportion,
    goldbach_unconditional_window_density,
    @goldbach_unconditional_iff_neg_one_mem_or_double,
    dual_family_exceptional_unconditional,
    goldbach_unconditional_energy_two_third,
    goldbach_unconditional_exceptional_third_of_energy,
    goldbach_unconditional_exceptional_half,
    goldbach_unconditional_diffAt_exceptional_half,
    goldbach_unconditional_diff_exceptional_half_range,
    goldbach_unconditional_diff_exceptional_half,
    goldbach_unconditional_signed_exceptional_half,
    goldbach_unconditional_sum_exceptional,
    goldbach_unconditional_diff_exceptional,
    goldbach_unconditional_signed_exceptional,
    goldbach_unconditional_sum_exceptional_three_quarters,
    goldbach_unconditional_diff_exceptional_three_quarters,
    goldbach_unconditional_signed_exceptional_three_quarters,
    goldbach_unconditional_power_saving,
    goldbach_unconditional_power_saving_range,
    goldbach_unconditional_power_saving_third,
    goldbach_unconditional_subroot,
    goldbach_unconditional_subroot_diff,
    goldbach_unconditional_subroot_both,
    goldbach_unconditional_subroot_sixth,
    goldbach_unconditional_subroot_diff_sixth,
    goldbach_unconditional_subroot_both_sixth,
    goldbach_unconditional_subroot_fifth,
    goldbach_unconditional_subroot_diff_fifth,
    goldbach_unconditional_subroot_both_fifth,
    goldbach_unconditional_subroot_quarter,
    goldbach_unconditional_subroot_diff_quarter,
    goldbach_unconditional_subroot_both_quarter,
    goldbach_unconditional_sum_energy,
    goldbach_unconditional_diff_energy,
    goldbach_unconditional_small_energy_sets,
    goldbach_unconditional_progression_sum,
    goldbach_unconditional_progression_diff,
    goldbach_unconditional_progression_sum_sqrt,
    goldbach_unconditional_progression_diff_sqrt,
    goldbach_unconditional_row_sum_energy,
    goldbach_unconditional_row_diff_energy,
    goldbach_unconditional_progression_contains_sum,
    goldbach_unconditional_progression_contains_diff,
    goldbach_unconditional_nearby_both,
    goldbach_unconditional_three_primes,
    goldbach_unconditional_four_primes,
    goldbach_unconditional_plus_two_squares,
    goldbach_unconditional_plus_two_squares_diff,
    goldbach_unconditional_plus_two_squares_both,
    linnik_four_powers_grh_unconditional,
    linnik_four_powers_grh_weighted_unconditional,
    goldbach_unconditional_third_summand,
    three_primes_unconditional,
    two_primes_and_kth_power_unconditional,
    goldbach_unconditional_moving_window,
    charSumBound_unconditional,
    majorArcBound_unconditional,
    majorArcSqrtBound_log_sq_unconditional,
    parity_pair_count_of,
    parity_two_shapes_of,
    parity_two_p_of,
    parity_two_pq_of,
    parity_tower_of,
    jacobiOdd,
    @parity_pair_count_valuation,
    @parity_rho_odd_iff_prime_pow_sq,
    @parity_shape_pair_count_mod_two,
    @parity_prime_double_counts,
    @parity_prime_double_split_shapes,
    dilution_barrier,
    dilution_barrier_grh,
    dilution_barrier_exact
  ⟩

end Goldbach.Unconditional
