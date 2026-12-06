import Goldbach.DoubleSieve3
import Goldbach.EnergyDoubleSieve3Closing
import Goldbach.EnergyDoubleSieve3Corollaries

/-!
# Theorem A at exponent 17/131: hereditary `k`-fold energy of the Goldbach exceptional set (assembly)

This stage takes the profile mass (A2m), the certified means (C2) and the certificate (D2-data) as hypotheses,
exactly as `goldbach_exceptional_double_sieve3_of`; the hypothesis-free theorems are added when those modules exist.
-/

namespace Goldbach

/-- The energy theorem at 17/131 with the outstanding inputs as hypotheses. -/
theorem goldbach_energy_seventeen_131sts_of (hMass2 : ds3_rho_mass2) (hMass5 : ds3_rho_mass5)
    (hGrid : ds3_grid_error) (hLB : ds3_mean_lower) (τm τp : DSTable)
    (hcert : ds3Certificate τm τp (1 / 3000)) : ds3_energy_target :=
  fun H k hk ε hε => EnergyDS3.energy_ds3_of ds3_signs_minus_of ds3_signs_plus_of
    (ds3_gap_of ds3_signs_minus_of ds3_signs_plus_of ds3_R_basic_of ds3_classes_of
      (ds3_marked_mean_of ds3_rough_count_of ds_delay_of) ds3_rho_regular_of
      hMass2 hMass5 ds_delay_of hGrid hLB)
    ds3_prime_whole_of (ds3_R_norm_of ds3_R_basic_of ds3_rho_regular_of)
    (ds3_R_envelope_of ds3_rho_regular_of)
    (ds3_R_window_of ds3_step_window_closed)
    ds3_rho_regular_of ds3_rect_sizes_of ds3_weight_norm_of ds3_decomposition_of
    ds3_rect_modes_of ds3_typeI_level_of
    τm τp (1 / 3000) (by norm_num) hcert H k hk ε hε

/-- The energy theorem at 17/131 with A2m and C2 composed; only the data certificate remains a hypothesis. -/
theorem goldbach_energy_seventeen_131sts_of_certificate (τm τp : DSTable)
    (hcert : ds3Certificate τm τp (1 / 3000)) : ds3_energy_target :=
  goldbach_energy_seventeen_131sts_of ds3_rho_mass2_of ds3_rho_mass5_of ds3_grid_error_of ds3_mean_lower_of
    τm τp hcert

/-- **Theorem A at exponent 17/131:** every subset `A` of the exceptional set has `k`-fold additive energy at least
`|A|^{2k}·X^{−(17/131+ε)}`, using GRH. -/
theorem goldbach_energy_seventeen_131sts : ds3_energy_target :=
  goldbach_energy_seventeen_131sts_of_certificate dsTau3Minus dsTau3Plus ds3_certificate

theorem goldbach_energy_two_seventeen_131sts (H : DirichletLZerosOnLine) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy 2 A : ℝ) ≥ (A.card : ℝ) ^ 4 * (X : ℝ) ^ (-(ds3Theta + ε)) :=
  goldbach_energy_two_seventeen_131sts_of goldbach_energy_seventeen_131sts H ε hε

theorem goldbach_small_energy_seventeen_131sts (H : DirichletLZerosOnLine) (k : ℕ) (hk : 1 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X, ∀ κ : ℝ, 0 ≤ κ →
      (energy k A : ℝ) ≤ κ * (A.card : ℝ) ^ k →
      (A.card : ℝ) ^ k ≤ κ * (X : ℝ) ^ (ds3Theta + ε) :=
  goldbach_small_energy_seventeen_131sts_of goldbach_energy_seventeen_131sts H k hk ε hε

end Goldbach
