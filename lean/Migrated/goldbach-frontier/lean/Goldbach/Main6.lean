import Goldbach.Main5
import Goldbach.SubrootSharp

/-! # Goldbach exceptional sets with every sub-square-root exponent `η < 1/6` -/

namespace Goldbach

open scoped Classical

/-- Under GRH, the Goldbach sum exceptions satisfy the bound for every `0 < η < 1/6`. -/
theorem goldbach_subroot_sixth (H : DirichletLZerosOnLine) :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  obtain ⟨C, B, hC, henergy⟩ := goldbach_sum_energy H
  exact SubrootSharp.subroot_abstract sumFailures (fun _ => Finset.filter_subset _ _)
    ⟨C, B, hC, fun X hX => henergy X (sumFailures X) hX Finset.Subset.rfl⟩
    (goldbach_progression_sum H)

/-- Under GRH, the same bound holds for differences with the larger prime at most `4X`. -/
theorem goldbach_subroot_diff_sixth (H : DirichletLZerosOnLine) :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  obtain ⟨C, B, hC, henergy⟩ := goldbach_diff_energy H
  exact SubrootSharp.subroot_abstract diffFailuresAt (fun _ => Finset.filter_subset _ _)
    ⟨C, B, hC, fun X hX => henergy X (diffFailuresAt X) hX Finset.Subset.rfl⟩
    (goldbach_progression_diff H)

/-- Under GRH, the same bound holds for the number missing at least one representation. -/
theorem goldbach_subroot_both_sixth (H : DirichletLZerosOnLine) :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
        C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  intro η hη hηsixth
  obtain ⟨C₁, hC₁, hsum⟩ := goldbach_subroot_sixth H η hη hηsixth
  obtain ⟨C₂, hC₂, hdiff⟩ := goldbach_subroot_diff_sixth H η hη hηsixth
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun X hX => ?_⟩
  have hcard : (((sumFailures X ∪ diffFailuresAt X).card : ℝ)) ≤
      ((sumFailures X).card : ℝ) + ((diffFailuresAt X).card : ℝ) := by
    exact_mod_cast Finset.card_union_le (sumFailures X) (diffFailuresAt X)
  calc
    _ ≤ ((sumFailures X).card : ℝ) + ((diffFailuresAt X).card : ℝ) := hcard
    _ ≤ C₁ * Real.sqrt X * Real.exp (-(Real.log X) ^ η) +
          C₂ * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := add_le_add (hsum X hX) (hdiff X hX)
    _ = _ := by rw [add_mul, add_mul]

end Goldbach
