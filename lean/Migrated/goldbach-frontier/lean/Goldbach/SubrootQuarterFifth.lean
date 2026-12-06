import Goldbach.SubrootQuarter
import Goldbach.SubrootQuarterFifthModel
import Goldbach.Main2

namespace Goldbach
open scoped Classical

namespace SubrootQuarter

def Bound (E : ℕ → Finset ℕ) (η : ℝ) : Prop :=
  ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((E X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ η))

theorem sum_bound {n : ℕ} (hn : 1 ≤ n) (h : ∃ W : ℝ, 0 < W ∧ Covered n W)
    (H : DirichletLZerosOnLine) : Bound sumFailures (1 / (n : ℝ)) := by
  obtain ⟨C, B, hC, hE⟩ := goldbach_sum_energy H
  exact endpoint hn h sumFailures (fun _ => Finset.filter_subset _ _)
    ⟨C, B, hC, fun X hX => hE X _ hX Finset.Subset.rfl⟩ (goldbach_progression_sum H)

theorem diff_bound {n : ℕ} (hn : 1 ≤ n) (h : ∃ W : ℝ, 0 < W ∧ Covered n W)
    (H : DirichletLZerosOnLine) : Bound diffFailuresAt (1 / (n : ℝ)) := by
  obtain ⟨C, B, hC, hE⟩ := goldbach_diff_energy H
  exact endpoint hn h diffFailuresAt (fun _ => Finset.filter_subset _ _)
    ⟨C, B, hC, fun X hX => hE X _ hX Finset.Subset.rfl⟩ (goldbach_progression_diff H)

theorem union_bound {A B : ℕ → Finset ℕ} {η : ℝ} (hA : Bound A η) (hB : Bound B η) :
    Bound (fun X => A X ∪ B X) η := by
  obtain ⟨a, C, ha, hC, h₁⟩ := hA
  obtain ⟨b, D, hb, hD, h₂⟩ := hB
  refine ⟨min a b, C+D, lt_min ha hb, add_pos hC hD, fun X hX => ?_⟩
  have ht := Real.rpow_nonneg (Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast (by omega : 1 ≤ X))) η
  have mono (q : ℝ) (hq : min a b ≤ q) :
      Real.exp (-(q * (Real.log X) ^ η)) ≤ Real.exp (-(min a b * (Real.log X) ^ η)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hq ht))
  have hcard : (((A X ∪ B X).card : ℝ)) ≤ ((A X).card : ℝ) + ((B X).card : ℝ) := by
    exact_mod_cast Finset.card_union_le (A X) (B X)
  rw [add_mul, add_mul]
  exact hcard.trans (add_le_add ((h₁ X hX).trans (mul_le_mul_of_nonneg_left
    (mono a (min_le_left _ _)) (by positivity))) ((h₂ X hX).trans (mul_le_mul_of_nonneg_left
    (mono b (min_le_right _ _)) (by positivity))))

end SubrootQuarter

/-- Goldbach sum exceptions at the fifth-root endpoint. -/
theorem goldbach_subroot_fifth (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ))) :=
  SubrootQuarter.sum_bound (by decide) SubrootQuarter.covered_fifth H

/-- Difference exceptions at height `4X`. -/
theorem goldbach_subroot_diff_fifth (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((diffFailuresAt X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ))) :=
  SubrootQuarter.diff_bound (by decide) SubrootQuarter.covered_fifth H

/-- Exceptions to having both representations. -/
theorem goldbach_subroot_both_fifth (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((sumFailures X ∪ diffFailuresAt X).card : ℝ) ≤
        C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ))) :=
  SubrootQuarter.union_bound (A := sumFailures) (B := diffFailuresAt)
    (goldbach_subroot_fifth H) (goldbach_subroot_diff_fifth H)

end Goldbach
