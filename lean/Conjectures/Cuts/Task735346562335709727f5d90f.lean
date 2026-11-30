import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

theorem Conjectures.Cuts.Task735346562335709727f5d90f : (∀ (x1 : ℝ), (5 : ℝ) < x1 → (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1) := by
  intro x1 hx1 _
  have h5 : (467553 / 100000 : ℝ) ≤ 5 := by norm_num
  linarith
