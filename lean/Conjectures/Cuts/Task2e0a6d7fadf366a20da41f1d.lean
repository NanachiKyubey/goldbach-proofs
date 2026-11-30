import Mathlib

theorem Conjectures.Cuts.Task2e0a6d7fadf366a20da41f1d : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 → (↑x1 : ℝ) ^ ((3 / 4 : ℝ) + x3 / (2 : ℝ)) ≤ (↑x1 : ℝ) ^ ((3 / 4 : ℝ) + x3)) := by
  intro x1 hx1 x3 hx3
  have hbase : (1 : ℝ) ≤ (x1 : ℝ) := by
    have h2 : (2 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hx1
    linarith
  have hexp : (3 / 4 : ℝ) + x3 / (2 : ℝ) ≤ (3 / 4 : ℝ) + x3 := by linarith
  exact Real.rpow_le_rpow_of_exponent_le hbase hexp
