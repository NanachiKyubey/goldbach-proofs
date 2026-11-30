import Mathlib

theorem Conjectures.Cuts.Task53923dbd00b7ecaa3d598acf : (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ (x3 : ℝ), (0 : ℝ) < x3 → (↑x1 : ℝ) ^ (x3 / (2 : ℝ)) ≤ (↑x1 : ℝ) ^ x3) := by
  intro N hN e he
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
