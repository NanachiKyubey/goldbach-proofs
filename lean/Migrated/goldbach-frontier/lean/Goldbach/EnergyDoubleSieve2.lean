import Goldbach.DoubleSieve2
import Goldbach.EnergyDoubleSieve2Closing
import Goldbach.EnergyDoubleSieve2Corollaries

/-!
# Theorem A at exponent 11/84: hereditary `k`-fold energy of the Goldbach exceptional set (assembly)

This stage takes the profile mass (A2m), the certified means (C2) and the certificate (D2-data) as hypotheses,
exactly as `goldbach_exceptional_double_sieve2_of`; the hypothesis-free theorems are added when those modules exist.
-/

namespace Goldbach

/-- The energy theorem at 11/84 with the outstanding inputs as hypotheses. -/
theorem goldbach_energy_eleven_84ths_of (hMass2 : ds2_rho_mass2) (hMass5 : ds2_rho_mass5)
    (hGrid : ds2_grid_error) (hLB : ds2_mean_lower) (τm τp : DSTable)
    (hcert : ds2Certificate τm τp (1 / 3000)) : ds2_energy_target :=
  fun H k hk ε hε => EnergyDS2.energy_ds2_of ds2_signs_minus_of ds2_signs_plus_of
    (ds2_gap_of ds2_signs_minus_of ds2_signs_plus_of ds2_R_basic_of ds2_classes_of
      (ds2_marked_mean_of ds2_rough_count_of ds_delay_of) ds2_rho_regular_of
      hMass2 hMass5 ds_delay_of hGrid hLB)
    ds2_prime_whole_of (ds2_R_norm_of ds2_R_basic_of ds2_rho_regular_of)
    (ds2_R_envelope_of ds2_rho_regular_of)
    (ds2_R_window_of ds2_step_window_closed)
    ds2_rho_regular_of ds2_rect_sizes_of ds2_weight_norm_of ds2_decomposition_of
    ds2_rect_modes_of ds2_typeI_level_of
    τm τp (1 / 3000) (by norm_num) hcert H k hk ε hε

/-- The energy theorem at 11/84 with A2m and C2 composed; only the data certificate remains a hypothesis. -/
theorem goldbach_energy_eleven_84ths_of_certificate (τm τp : DSTable)
    (hcert : ds2Certificate τm τp (1 / 3000)) : ds2_energy_target :=
  goldbach_energy_eleven_84ths_of ds2_rho_mass2_of ds2_rho_mass5_of ds2_grid_error_of ds2_mean_lower_of
    τm τp hcert

/-- **Theorem A at exponent 11/84:** every subset `A` of the exceptional set has `k`-fold additive energy at least
`|A|^{2k}·X^{−(11/84+ε)}`, using GRH. -/
theorem goldbach_energy_eleven_84ths : ds2_energy_target :=
  goldbach_energy_eleven_84ths_of_certificate dsTau2Minus dsTau2Plus ds2_certificate

theorem goldbach_energy_two_eleven_84ths (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(ds2Theta + ε)) :=
  goldbach_energy_two_eleven_84ths_of goldbach_energy_eleven_84ths H ε hε

theorem goldbach_small_energy_eleven_84ths (H : DirichletLZerosOnLine) (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ (ds2Theta + ε) :=
  goldbach_small_energy_eleven_84ths_of goldbach_energy_eleven_84ths H k hk ε hε

end Goldbach
