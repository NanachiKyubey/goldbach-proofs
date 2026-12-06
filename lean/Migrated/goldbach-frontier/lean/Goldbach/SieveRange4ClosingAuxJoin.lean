import Goldbach.SieveRange4Closing
import Goldbach.SieveRange4Pieces
import Goldbach.SieveRange4Gap

/-!
# Stage 4 (θ = 1/7): the target from the three physical-weight interfaces

Modules E (`SieveRange4Pieces`), G (`SieveRange4Gap`) and F (`SieveRange4Closing`) are proved
against the frozen interfaces, so nothing else of the closing chain is open: the target needs only
the three interfaces about the physical weight `sr4W` that come from the sign, rough-count, mean
certificate and mean modules, namely `sr4_signs`, `sr4_mean` and `sr4_classes`.
-/

namespace Goldbach

/-- `sr4_target_of` with the nine interfaces of modules E and G discharged. -/
theorem sr4_target_of_physical (hSigns : sr4_signs) (hMean : sr4_mean) (hClasses : sr4_classes) :
    sr4_target :=
  sr4_target_of hSigns hMean hClasses sr4_rect_sizes_of sr4_decomposition_of sr4_rect_modes_of
    sr4_typeI_mass_of sr4_model_coefficient_of sr4_failure_gap_of sr4_weight_norm_of
    sr4_mixed_test_of sr4_usable_mass_of

/-- The final statement of stage 4, modulo the three interfaces of the physical weight. -/
theorem goldbach_exceptional_sieve_weights_seventh_of_physical (hSigns : sr4_signs)
    (hMean : sr4_mean) (hClasses : sr4_classes) (H : DirichletLZerosOnLine) (θ : ℝ)
    (hθ : (1 / 7 : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  sr4_target_of_physical hSigns hMean hClasses H θ (by simpa [sr4Theta] using hθ)

end Goldbach
