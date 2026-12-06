import Goldbach.Main7

/-! Exceptional sets for sums and bounded differences. -/

namespace Goldbach.Canonical

open Finset
open scoped Classical

theorem goldbach_exceptional_half (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n))).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  simpa only [Goldbach.sumFailures] using Goldbach.goldbach_exceptional_half H

theorem goldbach_diffAt_exceptional_half (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q))).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  simpa only [Goldbach.diffFailuresAt] using Goldbach.goldbach_diffAt_exceptional_half H

theorem goldbach_diff_exceptional_half_range (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((((Icc 1 X).filter (fun h =>
        Even h ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + h = q))).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  simpa only [Goldbach.diffFailures] using Goldbach.goldbach_diff_exceptional_half_range H

theorem goldbach_diff_exceptional_half (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X Y : ℕ, 2 ≤ X → 4 * X ≤ Y →
      ((((Icc 1 X).filter (fun h =>
        Even h ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ Y ∧ p + h = q))).card : ℝ) ≤ C * (Y : ℝ) ^ (1/2 : ℝ) * (Real.log Y) ^ B := by
  simpa only [Goldbach.diffFailures] using Goldbach.goldbach_diff_exceptional_half H

theorem goldbach_signed_exceptional_half (H : DirichletLZerosOnLine) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ((((Icc X (2 * X)).filter (fun n => Even n ∧
        (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 8 * X ∧ p + n = q))).card : ℝ) ≤ C * (X : ℝ) ^ (1/2 : ℝ) * (Real.log X) ^ B := by
  simpa only [Goldbach.signedFailures] using Goldbach.goldbach_signed_exceptional_half H

theorem goldbach_subroot_grh (H : DirichletLZerosOnLine) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n))).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  simpa only [Goldbach.sumFailures] using Goldbach.goldbach_subroot_grh H

theorem goldbach_subroot_diff_grh (H : DirichletLZerosOnLine) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q))).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  simpa only [Goldbach.diffFailuresAt] using Goldbach.goldbach_subroot_diff_grh H

theorem goldbach_subroot_both_grh (H : DirichletLZerosOnLine) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ X : ℕ, 3 ≤ X →
      (((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)) ∪ ((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q))).card : ℝ)) ≤
        C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  simpa only [Goldbach.sumFailures, Goldbach.diffFailuresAt] using Goldbach.goldbach_subroot_both_grh H

theorem goldbach_subroot_sixth (H : DirichletLZerosOnLine) :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n))).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  simpa only [Goldbach.sumFailures] using Goldbach.goldbach_subroot_sixth H

theorem goldbach_subroot_diff_sixth (H : DirichletLZerosOnLine) :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q))).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  simpa only [Goldbach.diffFailuresAt] using Goldbach.goldbach_subroot_diff_sixth H

theorem goldbach_subroot_both_sixth (H : DirichletLZerosOnLine) :
    ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)) ∪ ((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q))).card : ℝ)) ≤
        C * Real.sqrt X * Real.exp (-(Real.log X) ^ η) := by
  simpa only [Goldbach.sumFailures, Goldbach.diffFailuresAt] using Goldbach.goldbach_subroot_both_sixth H

theorem goldbach_subroot_fifth (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n))).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ))) := by
  simpa only [Goldbach.sumFailures] using Goldbach.goldbach_subroot_fifth H

theorem goldbach_subroot_diff_fifth (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q))).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ))) := by
  simpa only [Goldbach.diffFailuresAt] using Goldbach.goldbach_subroot_diff_fifth H

theorem goldbach_subroot_both_fifth (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)) ∪ ((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q))).card : ℝ) ≤
        C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 5 : ℝ))) := by
  simpa only [Goldbach.sumFailures, Goldbach.diffFailuresAt] using Goldbach.goldbach_subroot_both_fifth H

theorem goldbach_subroot_quarter (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n))).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) := by
  simpa only [Goldbach.sumFailures] using Goldbach.goldbach_subroot_quarter H

theorem goldbach_subroot_diff_quarter (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q))).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) := by
  simpa only [Goldbach.diffFailuresAt] using Goldbach.goldbach_subroot_diff_quarter H

theorem goldbach_subroot_both_quarter (H : DirichletLZerosOnLine) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ((((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n)) ∪ ((Icc X (2 * X)).filter (fun n =>
        Even n ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * X ∧ p + n = q))).card : ℝ) ≤
        C * Real.sqrt X * Real.exp (-(c * (Real.log X) ^ (1 / 4 : ℝ))) := by
  simpa only [Goldbach.sumFailures, Goldbach.diffFailuresAt] using Goldbach.goldbach_subroot_both_quarter H

end Goldbach.Canonical
