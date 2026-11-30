import Mathlib

theorem Conjectures.Cuts.Task23965c820cfc21ddc8c9fdb6 : (∀ (x1 : ℝ), ((10 : ℝ) ^ (17 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / (2 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 ≤ (10 : ℝ) ^ (18 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) := by
  intro x h1 _ h3
  exfalso
  norm_num at h1 h3
  linarith
