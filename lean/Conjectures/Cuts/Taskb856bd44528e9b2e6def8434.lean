import Mathlib

theorem Conjectures.Cuts.Taskb856bd44528e9b2e6def8434 :
    (∀ (x1 : ℝ), (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (9 : ℕ) → (0 : ℝ) ≤ x1) := by
  intro x1 h1 _
  have h0 : (0 : ℝ) ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) := by norm_num
  linarith
