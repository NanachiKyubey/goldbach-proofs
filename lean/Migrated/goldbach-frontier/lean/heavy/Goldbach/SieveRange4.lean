import Goldbach.SieveRange3Rough
import Goldbach.SieveRange4Sign
import Goldbach.SieveRange4Rough
import Goldbach.SieveRange4MeanCert
import Goldbach.SieveRange4Mean
import Goldbach.SieveRange4ClosingAuxJoin

/-!
# Theorem B, stage 4: the divisor-weight minorant, exponent 1/7

Assembly of the modules proved against the interface statements of `Goldbach.SieveRange4Defs`.
For every `θ > 1/7` there is `C` with at most `C X^θ`
even numbers in `[X, 2X]` that are not a sum of two primes.
-/

namespace Goldbach

/-- The three physical-weight interfaces, discharged from the module theorems
(argument shapes as in stage 3: `SieveRange3.lean`). -/
theorem sr4_physical_inputs : sr4_signs ∧ sr4_mean ∧ sr4_classes := by
  have hDelay : sr3_delay := sr3_delay_of
  have hRough : sr4_rough_count := sr4_rough_count_of
  have hCert : sr4_mean_certificate := sr4_mean_certificate_of
  have hSigns : sr4_signs := sr4_signs_of sr4_table_bounds_of sr4_sign_certificate_of
  have hMean : sr4_mean := sr4_mean_of hRough hDelay hCert
  exact ⟨hSigns, hMean, sr4_classes_of⟩

/-- Under `DirichletLZerosOnLine`: for every `θ > 1/7`, `#sumFailures X ≤ C X^θ`. -/
theorem goldbach_exceptional_sieve_weights_seventh (H : DirichletLZerosOnLine) (θ : ℝ)
    (hθ : (1 / 7 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ := by
  obtain ⟨hSigns, hMean, hClasses⟩ := sr4_physical_inputs
  exact goldbach_exceptional_sieve_weights_seventh_of_physical hSigns hMean hClasses H θ hθ

end Goldbach
