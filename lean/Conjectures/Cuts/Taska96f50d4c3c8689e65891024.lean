import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

theorem Conjectures.Cuts.Taska96f50d4c3c8689e65891024 : (∀ (x1 x2 : ℝ), x1 ≤ x2 → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) → ∃ (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ) (x8 : Fin (17 : ℕ) → ℝ), (∀ (x9 : Fin (17 : ℕ)), x7 x9 ^ (2 : ℕ) + x8 x9 ^ (2 : ℕ) = (1 : ℝ) ∧ |x7 x9| + |x8 x9| ≤ (2 : ℝ) * x5 x9 ∧ |x7 x9| + |x8 x9| ≤ (2 : ℝ) * (x2 - x5 x9) ∧ |x7 x9| + |x8 x9| ≤ (2 : ℝ) * x6 x9 ∧ |x7 x9| + |x8 x9| ≤ (2 : ℝ) * (x2 - x6 x9)) ∧ ∀ (x9 x10 : Fin (17 : ℕ)), x9 ≠ x10 → ∀ (x12 x13 : ℝ), |x7 x9 * (x12 - x5 x9) + x8 x9 * (x13 - x6 x9)| < (1 / 2 : ℝ) ∧ |-x8 x9 * (x12 - x5 x9) + x7 x9 * (x13 - x6 x9)| < (1 / 2 : ℝ) → ¬(|x7 x10 * (x12 - x5 x10) + x8 x10 * (x13 - x6 x10)| < (1 / 2 : ℝ) ∧ |-x8 x10 * (x12 - x5 x10) + x7 x10 * (x13 - x6 x10)| < (1 / 2 : ℝ))) := by
  intro x1 x2 hx12 hp
  obtain ⟨cx, cy, a, b, hbox, hsep⟩ := hp
  refine ⟨cx, cy, a, b, ?_, hsep⟩
  intro i
  refine ⟨(hbox i).1, (hbox i).2.1, ?_, (hbox i).2.2.2.1, ?_⟩
  · linarith [hx12, (hbox i).2.2.1]
  · linarith [hx12, (hbox i).2.2.2.2]
