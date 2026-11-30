import Mathlib

theorem Conjectures.Cuts.Task4f48f56338ad038436c1bdb9 :
    ∀ (x1 x2 : ℝ), x1 ≤ x2 → ((0 : ℝ) ≤ x1 ∧ ∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) → (0 : ℝ) ≤ x2 ∧ ∃ (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ) (x8 : Fin (17 : ℕ) → ℝ), (∀ (x9 : Fin (17 : ℕ)), x7 x9 ^ (2 : ℕ) + x8 x9 ^ (2 : ℕ) = (1 : ℝ) ∧ |x7 x9| + |x8 x9| ≤ (2 : ℝ) * x5 x9 ∧ |x7 x9| + |x8 x9| ≤ (2 : ℝ) * (x2 - x5 x9) ∧ |x7 x9| + |x8 x9| ≤ (2 : ℝ) * x6 x9 ∧ |x7 x9| + |x8 x9| ≤ (2 : ℝ) * (x2 - x6 x9)) ∧ ∀ (x9 x10 : Fin (17 : ℕ)), x9 ≠ x10 → ∀ (x12 x13 : ℝ), |x7 x9 * (x12 - x5 x9) + x8 x9 * (x13 - x6 x9)| < (1 / 2 : ℝ) ∧ |-x8 x9 * (x12 - x5 x9) + x7 x9 * (x13 - x6 x9)| < (1 / 2 : ℝ) → ¬(|x7 x10 * (x12 - x5 x10) + x8 x10 * (x13 - x6 x10)| < (1 / 2 : ℝ) ∧ |-x8 x10 * (x12 - x5 x10) + x7 x10 * (x13 - x6 x10)| < (1 / 2 : ℝ)) := by
  intro x1 x2 h12 h
  obtain ⟨h0, x4, x5, x6, x7, hbox, hdisj⟩ := h
  refine ⟨le_trans h0 h12, x4, x5, x6, x7, ?_, ?_⟩
  · intro i
    obtain ⟨hu, hv1, hv2, hv3, hv4⟩ := hbox i
    refine ⟨hu, hv1, ?_, hv3, ?_⟩
    · linarith
    · linarith
  · intro i j hij X Y hXY
    exact hdisj i j hij X Y hXY
