import Goldbach.DoubleSieve4Analytic
import Goldbach.EnergyDoubleSieve4Closing
import Goldbach.EnergyDoubleSieve4Corollaries

/-!
# Theorem A at exponent 83/641: hereditary `k`-fold energy of the Goldbach exceptional set (assembly)

The energy join exposes a theorem parametrized by a finite certificate.
-/

namespace Goldbach

/-- The energy theorem at 83/641 with the outstanding inputs as hypotheses. -/
theorem goldbach_energy_eighty_three_641sts_of (hMass2 : ds4_rho_mass2) (hMass5 : ds4_rho_mass5)
    (hGrid : ds4_grid_error) (hLB : ds4_mean_lower) (τm τp : DSTable)
    (hcert : ds4Certificate τm τp (1 / 12000)) : ds4_energy_target :=
  fun H k hk ε hε => EnergyDS4.energy_ds4_of ds4_signs_minus_of ds4_signs_plus_of
    (ds4_gap_of ds4_signs_minus_of ds4_signs_plus_of ds4_R_basic_of ds4_classes_of
      (ds4_marked_mean_of ds4_rough_count_of ds_delay_of) ds4_rho_regular_of
      hMass2 hMass5 ds_delay_of hGrid hLB)
    ds4_prime_whole_of (ds4_R_norm_of ds4_R_basic_of ds4_rho_regular_of)
    (ds4_R_envelope_of ds4_rho_regular_of)
    (ds4_R_window_of ds4_step_window_closed)
    ds4_rho_regular_of ds4_rect_sizes_of ds4_weight_norm_of ds4_decomposition_of
    ds4_rect_modes_of ds4_typeI_level_of
    τm τp (1 / 12000) (by norm_num) hcert H k hk ε hε

/-- The energy theorem at 83/641 with A2m and C2 composed; only the data certificate remains a hypothesis. -/
theorem goldbach_energy_eighty_three_641sts_of_certificate (τm τp : DSTable)
    (hcert : ds4Certificate τm τp (1 / 12000)) : ds4_energy_target :=
  goldbach_energy_eighty_three_641sts_of ds4_rho_mass2_of ds4_rho_mass5_of ds4_grid_error_of ds4_mean_lower_of
    τm τp hcert

end Goldbach
