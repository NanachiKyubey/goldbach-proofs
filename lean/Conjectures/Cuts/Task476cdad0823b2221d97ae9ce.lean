import Mathlib

theorem Conjectures.Cuts.Task476cdad0823b2221d97ae9ce : (∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → (750 : ℝ) ≤ Real.log x1 → x1 ≤ (1000000 : ℝ) → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1) := by
  first
  | intros <;> linarith
  | intros <;> omega
  | intros <;> norm_num
  | intros <;> norm_num at * <;> linarith
  | intros <;> push_cast <;> linarith
  | intros <;> simp_all <;> linarith
  | intros <;> nlinarith
