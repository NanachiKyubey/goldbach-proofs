import Goldbach.DoubleSieve2Closing
import Goldbach.DoubleSieve2Gap
import Goldbach.DoubleSieve2Signs
import Goldbach.DoubleSieve2Pieces
import Goldbach.DoubleSieve2Rough
import Goldbach.DoubleSieve2Mean
import Goldbach.DoubleSieve2ProfileReg
import Goldbach.DoubleSieve2Box
import Goldbach.DoubleSieve2Variance
import Goldbach.DoubleSieve2Whole
import Goldbach.DoubleSieveRough
import Goldbach.DoubleSieve2ProfileMass
import Goldbach.DoubleSieve2MeanCert
import Goldbach.DoubleSieve2Certificate

/-!
# The double-sieve exceptional exponent at 11/84 (assembly, DS2)

`Goldbach.goldbach_exceptional_double_sieve2`: under `DirichletLZerosOnLine`, for every `θ > 11/84` the number of
even `n ∈ [X, 2X]` that are not a sum of two primes is at most `C·X^θ`. Grid 336/44/190, marks of one to four primes,
overshoot weight on products of two and of five primes, certified net `≥ 1/3000`.

This stage of the join takes the profile mass (module A2m), the certified means (module C2) and the certificate
(module D2-data) as hypotheses; the hypothesis-free theorem is added when those modules exist.
-/

namespace Goldbach

/-- The restricted step window of the overshoot weight, with modules B2, A2r and V2 composed. -/
theorem ds2_step_window_closed : ds2_step_window :=
  ds2_step_window_of ds2_box_window5_closed ds2_box_window2_closed ds2_rho_regular5_of ds2_rho_regular2_of

/-- The DS2 join with the outstanding inputs as hypotheses. -/
theorem goldbach_exceptional_double_sieve2_of (hMass2 : ds2_rho_mass2) (hMass5 : ds2_rho_mass5)
    (hGrid : ds2_grid_error) (hLB : ds2_mean_lower) (τm τp : DSTable)
    (hcert : ds2Certificate τm τp (1 / 3000)) : ds2_target :=
  ds2_target_of_certificate_of ds2_signs_minus_of ds2_signs_plus_of
    (ds2_gap_of ds2_signs_minus_of ds2_signs_plus_of ds2_R_basic_of ds2_classes_of
      (ds2_marked_mean_of ds2_rough_count_of ds_delay_of) ds2_rho_regular_of hMass2 hMass5 ds_delay_of
      hGrid hLB)
    ds2_mixed_test_of ds2_prime_whole_of (ds2_R_norm_of ds2_R_basic_of ds2_rho_regular_of)
    (ds2_R_low_of ds2_step_window_closed ds2_rho_regular_of) (ds2_R_envelope_of ds2_rho_regular_of)
    (ds2_R_window_of ds2_step_window_closed)
    ds2_rect_sizes_of ds2_weight_norm_of ds2_decomposition_of ds2_rect_modes_of ds2_typeI_mass_of
    τm τp (1 / 3000) (by norm_num) hcert

/-- The DS2 join with modules A2m and C2 composed; only the data certificate (module D2-data) remains a hypothesis. -/
theorem goldbach_exceptional_double_sieve2_of_certificate (τm τp : DSTable)
    (hcert : ds2Certificate τm τp (1 / 3000)) : ds2_target :=
  goldbach_exceptional_double_sieve2_of ds2_rho_mass2_of ds2_rho_mass5_of ds2_grid_error_of ds2_mean_lower_of
    τm τp hcert

/-- **The double-sieve exceptional exponent at 11/84.** Under `DirichletLZerosOnLine`, for every `θ > 11/84`, the number
of even `n ∈ [X, 2X]` that are not a sum of two primes is at most `C·X^θ`. -/
theorem goldbach_exceptional_double_sieve2 (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (11 / 84 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  goldbach_exceptional_double_sieve2_of_certificate dsTau2Minus dsTau2Plus ds2_certificate H θ
    (by simpa [ds2Theta] using hθ)

end Goldbach
