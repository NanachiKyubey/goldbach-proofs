import Mathlib

theorem Conjectures.Cuts.Task64c8b7209825cdbdf6e9e76c : (∀ x1 ≤ (99999999999999 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) := by
  first
  | intros <;> linarith
  | intros <;> omega
  | intros <;> norm_num
  | intros <;> norm_num at * <;> linarith
  | intros <;> push_cast <;> linarith
  | intros <;> simp_all <;> linarith
  | intros <;> nlinarith
