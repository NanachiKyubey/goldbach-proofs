import Goldbach.DoubleSieveClosing
import Goldbach.DoubleSieveGap
import Goldbach.DoubleSieveSigns
import Goldbach.DoubleSievePieces
import Goldbach.DoubleSieveRough
import Goldbach.DoubleSieveMean
import Goldbach.DoubleSieveMeanCert
import Goldbach.DoubleSieveProfile
import Goldbach.DoubleSieveCertificate
import Goldbach.DoubleSieveWholeClosed

/-!
# The double-sieve exceptional exponent (assembly)

`Goldbach.goldbach_exceptional_double_sieve`: under `DirichletLZerosOnLine`, for every `θ > 2/15` the number of even
`n ∈ [X, 2X]` that are not a sum of two primes is at most `C·X^θ`. The minorant `W⁻ ≤ Λ + R′` overshoots on
products of five primes and the overshoot is paid for by a majorant `W⁺ ≥ Λ`; the certified net is `≥ 1/50`.
-/

namespace Goldbach

/-- The join with the two whole-factor statements for the overshoot weight (module A2) as hypotheses. -/
theorem goldbach_exceptional_double_sieve_of (hRwin : ds_R_window) (hRlow : ds_R_low) : ds_target :=
  ds_target_of_certificate_of ds_signs_minus_of ds_signs_plus_of
    (ds_gap_of ds_signs_minus_of ds_signs_plus_of ds_R_basic_of ds_classes_of
      (ds_marked_mean_of ds_rough_count_of ds_delay_of) ds_rho_regular_of ds_rho_mass_of ds_delay_of
      ds_grid_error_of ds_mean_lower_of)
    ds_mixed_test_of ds_prime_whole_of (ds_R_norm_of ds_R_basic_of) hRlow ds_R_envelope_of hRwin
    ds_rect_sizes_of ds_weight_norm_of ds_decomposition_of ds_rect_modes_of ds_typeI_mass_of
    dsTauMinus dsTauPlus (1 / 50) (by norm_num) ds_certificate

/-- **Exceptional exponent 2/15.** Under GRH for Dirichlet `L`-functions, for every `θ > 2/15` the number of even
`n ∈ [X, 2X]` that are not a sum of two primes is at most `C·X^θ` (`sumFailures X` is that set). -/
theorem goldbach_exceptional_double_sieve (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (2 / 15 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  goldbach_exceptional_double_sieve_of ds_R_window_closed ds_R_low_closed H θ (by simpa [dsTheta] using hθ)

end Goldbach
