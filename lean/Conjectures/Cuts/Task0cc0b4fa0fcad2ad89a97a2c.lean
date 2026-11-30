import Mathlib

theorem Conjectures.Cuts.Task0cc0b4fa0fcad2ad89a97a2c : (∀ x1 ≤ (9999999999999999999 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → Real.log x1 ≤ (1500 : ℝ) → |Chebyshev.psi x1 - x1| ≤ 875e-9 * x1 / Real.log x1) := by
  first
  | intros <;> linarith
  | intros <;> omega
  | intros <;> norm_num
  | intros <;> norm_num at * <;> linarith
  | intros <;> push_cast <;> linarith
  | intros <;> simp_all <;> linarith
  | intros <;> nlinarith
