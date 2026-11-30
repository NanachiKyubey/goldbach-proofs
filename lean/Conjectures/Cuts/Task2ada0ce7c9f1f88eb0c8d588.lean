import Mathlib

theorem Conjectures.Cuts.Task2ada0ce7c9f1f88eb0c8d588 : (∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → (0 : ℝ) ≤ x1) := by
  intro x1 h1 hle
  have hpow : (0 : ℝ) < (10 : ℝ) ^ (9 : ℕ) := by norm_num
  exact le_of_lt (lt_trans hpow h1)
