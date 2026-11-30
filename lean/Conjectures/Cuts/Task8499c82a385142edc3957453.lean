import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

theorem Conjectures.Cuts.Task8499c82a385142edc3957453 : (∀ x1 ≤ (467553 / 100000 : ℝ), (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → ∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) := by
  intro x1 hx1L hp
  obtain ⟨cx, cy, a, b, hbox, hsep⟩ := hp
  refine ⟨cx, cy, a, b, ?_, hsep⟩
  intro i
  refine ⟨(hbox i).1, (hbox i).2.1, ?_, (hbox i).2.2.2.1, ?_⟩
  · linarith [hx1L, (hbox i).2.2.1]
  · linarith [hx1L, (hbox i).2.2.2.2]
