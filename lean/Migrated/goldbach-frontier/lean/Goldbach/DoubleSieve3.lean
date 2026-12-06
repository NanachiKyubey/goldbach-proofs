import Goldbach.DoubleSieve3Closing
import Goldbach.DoubleSieve3Gap
import Goldbach.DoubleSieve3Signs
import Goldbach.DoubleSieve3Pieces
import Goldbach.DoubleSieve3Rough
import Goldbach.DoubleSieve3Mean
import Goldbach.DoubleSieve3ProfileReg
import Goldbach.DoubleSieve3Box
import Goldbach.DoubleSieve3Variance
import Goldbach.DoubleSieve3Whole
import Goldbach.DoubleSieveRough
import Goldbach.DoubleSieve3ProfileMass
import Goldbach.DoubleSieve3MeanCert
import Goldbach.DoubleSieve3Certificate

/-!
# The double-sieve exceptional exponent at 17/131 (assembly, DS3)

`Goldbach.goldbach_exceptional_double_sieve3`: under `DirichletLZerosOnLine`, for every `θ > 17/131` the number of
even `n ∈ [X, 2X]` that are not a sum of two primes is at most `C·X^θ`. Grid 524/68/296, marks of one to four primes,
overshoot weight on products of two and of five primes, certified net `≥ 1/3000`.

This stage of the join takes the profile mass (module A2m), the certified means (module C2) and the certificate
(module D2-data) as hypotheses; the hypothesis-free theorem is added when those modules exist.
-/

namespace Goldbach

/-- The restricted step window of the overshoot weight, with modules B2, A2r and V2 composed. -/
theorem ds3_step_window_closed : ds3_step_window :=
  ds3_step_window_of ds3_box_window5_closed ds3_box_window2_closed ds3_rho_regular5_of ds3_rho_regular2_of

/-- The DS3 join with the outstanding inputs as hypotheses. -/
theorem goldbach_exceptional_double_sieve3_of (hMass2 : ds3_rho_mass2) (hMass5 : ds3_rho_mass5)
    (hGrid : ds3_grid_error) (hLB : ds3_mean_lower) (τm τp : DSTable)
    (hcert : ds3Certificate τm τp (1 / 3000)) : ds3_target :=
  ds3_target_of_certificate_of ds3_signs_minus_of ds3_signs_plus_of
    (ds3_gap_of ds3_signs_minus_of ds3_signs_plus_of ds3_R_basic_of ds3_classes_of
      (ds3_marked_mean_of ds3_rough_count_of ds_delay_of) ds3_rho_regular_of hMass2 hMass5 ds_delay_of
      hGrid hLB)
    ds3_mixed_test_of ds3_prime_whole_of (ds3_R_norm_of ds3_R_basic_of ds3_rho_regular_of)
    (ds3_R_low_of ds3_step_window_closed ds3_rho_regular_of) (ds3_R_envelope_of ds3_rho_regular_of)
    (ds3_R_window_of ds3_step_window_closed)
    ds3_rect_sizes_of ds3_weight_norm_of ds3_decomposition_of ds3_rect_modes_of ds3_typeI_mass_of
    τm τp (1 / 3000) (by norm_num) hcert

/-- The DS3 join with modules A2m and C2 composed; only the data certificate (module D2-data) remains a hypothesis. -/
theorem goldbach_exceptional_double_sieve3_of_certificate (τm τp : DSTable)
    (hcert : ds3Certificate τm τp (1 / 3000)) : ds3_target :=
  goldbach_exceptional_double_sieve3_of ds3_rho_mass2_of ds3_rho_mass5_of ds3_grid_error_of ds3_mean_lower_of
    τm τp hcert

/-- **The double-sieve exceptional exponent at 17/131.** Under `DirichletLZerosOnLine`, for every `θ > 17/131`, the number
of even `n ∈ [X, 2X]` that are not a sum of two primes is at most `C·X^θ`. -/
theorem goldbach_exceptional_double_sieve3 (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (17 / 131 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  goldbach_exceptional_double_sieve3_of_certificate dsTau3Minus dsTau3Plus ds3_certificate H θ
    (by simpa [ds3Theta] using hθ)

end Goldbach
