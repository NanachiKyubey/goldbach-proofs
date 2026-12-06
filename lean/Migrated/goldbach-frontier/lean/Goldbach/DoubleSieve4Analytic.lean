import Goldbach.DoubleSieve4Closing
import Goldbach.DoubleSieve4Gap
import Goldbach.DoubleSieve4Signs
import Goldbach.DoubleSieve4Pieces
import Goldbach.DoubleSieve4Rough
import Goldbach.DoubleSieve4Mean
import Goldbach.DoubleSieve4ProfileReg
import Goldbach.DoubleSieve4Box
import Goldbach.DoubleSieve4Variance
import Goldbach.DoubleSieve4Whole
import Goldbach.DoubleSieveRough
import Goldbach.DoubleSieve4ProfileMass
import Goldbach.DoubleSieve4MeanCert

/-!
# The double-sieve exceptional exponent at 83/641 (assembly, DS4)

`Goldbach.goldbach_exceptional_double_sieve4`: under `DirichletLZerosOnLine`, for every `θ > 83/641` the number of
even `n ∈ [X, 2X]` that are not a sum of two primes is at most `C·X^θ`. Grid 641/83/362, marks of one to four primes,
overshoot weight on products of two and of five primes, certified net `≥ 1/12000`.

The analytic join exposes a theorem parametrized by a finite certificate.
-/

namespace Goldbach

/-- The restricted step window of the overshoot weight, with modules B2, A2r and V2 composed. -/
theorem ds4_step_window_closed : ds4_step_window :=
  ds4_step_window_of ds4_box_window5_closed ds4_box_window2_closed ds4_rho_regular5_of ds4_rho_regular2_of

/-- The DS4 join with the outstanding inputs as hypotheses. -/
theorem goldbach_exceptional_double_sieve4_of (hMass2 : ds4_rho_mass2) (hMass5 : ds4_rho_mass5)
    (hGrid : ds4_grid_error) (hLB : ds4_mean_lower) (τm τp : DSTable)
    (hcert : ds4Certificate τm τp (1 / 12000)) : ds4_target :=
  ds4_target_of_certificate_of ds4_signs_minus_of ds4_signs_plus_of
    (ds4_gap_of ds4_signs_minus_of ds4_signs_plus_of ds4_R_basic_of ds4_classes_of
      (ds4_marked_mean_of ds4_rough_count_of ds_delay_of) ds4_rho_regular_of hMass2 hMass5 ds_delay_of
      hGrid hLB)
    ds4_mixed_test_of ds4_prime_whole_of (ds4_R_norm_of ds4_R_basic_of ds4_rho_regular_of)
    (ds4_R_low_of ds4_step_window_closed ds4_rho_regular_of) (ds4_R_envelope_of ds4_rho_regular_of)
    (ds4_R_window_of ds4_step_window_closed)
    ds4_rect_sizes_of ds4_weight_norm_of ds4_decomposition_of ds4_rect_modes_of ds4_typeI_mass_of
    τm τp (1 / 12000) (by norm_num) hcert

/-- The DS4 join with modules A2m and C2 composed; only the data certificate (module D2-data) remains a hypothesis. -/
theorem goldbach_exceptional_double_sieve4_of_certificate (τm τp : DSTable)
    (hcert : ds4Certificate τm τp (1 / 12000)) : ds4_target :=
  goldbach_exceptional_double_sieve4_of ds4_rho_mass2_of ds4_rho_mass5_of ds4_grid_error_of ds4_mean_lower_of
    τm τp hcert

end Goldbach
