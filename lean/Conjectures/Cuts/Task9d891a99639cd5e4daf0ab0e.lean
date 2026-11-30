import Mathlib

theorem Conjectures.Cuts.Task9d891a99639cd5e4daf0ab0e : (∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → (0 : ℝ) ≤ x1) := by
  intro x h8 h5
  have h : (0 : ℝ) < (10 : ℝ) ^ (8 : ℕ) := by norm_num
  linarith
