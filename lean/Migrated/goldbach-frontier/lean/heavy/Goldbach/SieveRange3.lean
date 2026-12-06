import Goldbach.SieveRange3Sign
import Goldbach.SieveRange3Rough
import Goldbach.SieveRange3MeanCert
import Goldbach.SieveRange3Mean
import Goldbach.SieveRange3Pieces
import Goldbach.SieveRange3Gap
import Goldbach.SieveRange3Closing

/-!
# Theorem B, stage 3: the divisor-weight minorant, exponent 23/160

Assembly of the seven modules proved against the interface statements of `Goldbach.SieveRange3Defs`.
Under `DirichletLZerosOnLine`, for every `θ > 23/160 = 0.14375` at most `C X^θ` even numbers in
`[X, 2X]` are not a sum of two primes.
-/

namespace Goldbach

/-- The twelve interfaces consumed by `sr3_target_of`, discharged from their proofs. -/
theorem sr3_inputs :
    sr3_signs ∧ sr3_mean ∧ sr3_classes ∧ sr3_rect_sizes ∧ sr3_decomposition ∧ sr3_rect_modes ∧
      sr3_typeI_mass ∧ sr3_model_coefficient ∧ sr3_failure_gap ∧ sr3_weight_norm ∧
      sr3_mixed_test ∧ sr3_usable_mass := by
  have hDelay : sr3_delay := sr3_delay_of
  have hRough : sr3_rough_count := sr3_rough_count_of
  have hCert : sr3_mean_certificate := sr3_mean_certificate_of hDelay
  have hSigns : sr3_signs := sr3_signs_of sr3_table_bounds_of sr3_sign_certificate_of
  have hMean : sr3_mean := sr3_mean_of hRough hDelay hCert
  exact ⟨hSigns, hMean, sr3_classes_of, sr3_rect_sizes_of, sr3_decomposition_of, sr3_rect_modes_of,
    sr3_typeI_mass_of, sr3_model_coefficient_of, sr3_failure_gap_of, sr3_weight_norm_of,
    sr3_mixed_test_of, sr3_usable_mass_of⟩

/-- Under GRH for Dirichlet L-functions: for every `θ > 23/160`, `#sumFailures X ≤ C X^θ`. -/
theorem goldbach_exceptional_sieve_weights (H : DirichletLZerosOnLine) (θ : ℝ)
    (hθ : (23 / 160 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := sr3_inputs
  exact sr3_target_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 H θ (by simpa [sr3Theta] using hθ)

end Goldbach
