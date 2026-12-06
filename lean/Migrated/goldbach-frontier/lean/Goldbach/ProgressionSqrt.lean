import Goldbach.ProgressionSqrtAuxAssembly
import Goldbach.ProgressionAuxRational

/-!
# Square-root bounds on progressions of prime-pair exceptions

Moving-window variance gives the square-root bound uniformly in the progression step.
The same scale governs the additive energy of every subset of exceptional indices.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- Square-root bound for exceptions on a progression, uniformly in the step. -/
def ProgressionSumBoundSqrt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
    (((range H).filter (fun j => n₀ + d * j ∈ sumFailures X)).card : ℝ) ≤
      C * Real.sqrt H * (Real.log (2 * X)) ^ B

/-- Square-root bound for prime-difference exceptions on a progression. -/
def ProgressionDiffBoundSqrt : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
    (((range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X)).card : ℝ) ≤
      C * Real.sqrt H * (Real.log (2 * X)) ^ B

/-- Local energy for any set of exceptional sum indices on a progression. -/
def RowSumEnergyBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
    A ⊆ (range H).filter (fun j => n₀ + d * j ∈ sumFailures X) →
    (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

/-- Local energy for any set of exceptional difference indices on a progression. -/
def RowDiffEnergyBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
    A ⊆ (range H).filter (fun j => n₀ + d * j ∈ diffFailuresAt X) →
    (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * (Real.log (2 * X)) ^ B * (Finset.addEnergy A A : ℝ)

theorem rowSumEnergyBound_of (hV : MovingWindowBound) : RowSumEnergyBound :=
  ProgressionSqrt.row_energy .sum hV Progression.model_rational_bound

theorem rowDiffEnergyBound_of (hV : MovingWindowBound) : RowDiffEnergyBound :=
  ProgressionSqrt.row_energy .difference hV Progression.model_rational_bound

private lemma card_le_of_energy (A : Finset ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hA : (A.card : ℝ) ^ 4 ≤ U * (Finset.addEnergy A A : ℝ)) : (A.card : ℝ) ≤ U := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa using hU
  have hpos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hc : (Finset.addEnergy A A : ℝ) ≤ (A.card : ℝ) ^ 3 := by
    exact_mod_cast ProgressionSqrt.addEnergy_le_card_cube A
  apply le_of_mul_le_mul_right _ (pow_pos hpos 3)
  calc
    _ = (A.card : ℝ) ^ 4 := by ring
    _ ≤ U * (Finset.addEnergy A A : ℝ) := hA
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hU

private lemma progression_count (kind : Progression.PairKind) (hV : MovingWindowBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
      ((Progression.hits (Progression.failures kind X) n₀ d H).card : ℝ) ≤
        C * Real.sqrt H * (Real.log (2 * X)) ^ B := by
  obtain ⟨C, B, hC, h⟩ := ProgressionSqrt.row_energy kind hV Progression.model_rational_bound
  refine ⟨C, B, hC, ?_⟩
  intro X n₀ d H hX hd
  have hL : 0 ≤ Real.log (2 * (X : ℝ)) := zero_le_one.trans (Progression.log_scale_ge_one hX)
  exact card_le_of_energy _ (by positivity) (h X n₀ d H _ hX hd Subset.rfl)

theorem progressionSumBoundSqrt_of (hV : MovingWindowBound) : ProgressionSumBoundSqrt :=
  progression_count .sum hV

theorem progressionDiffBoundSqrt_of (hV : MovingWindowBound) : ProgressionDiffBoundSqrt :=
  progression_count .difference hV

end Goldbach
