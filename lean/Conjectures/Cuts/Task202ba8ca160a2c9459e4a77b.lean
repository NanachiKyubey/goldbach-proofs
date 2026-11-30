import Mathlib

theorem Conjectures.Cuts.Task202ba8ca160a2c9459e4a77b : (∀ (x1 : ℝ) (x2 : ℕ) (x3 : ℕ → ℝ), ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, (x1 * x3 x4) ^ (2 : ℕ) ≤ x1 * (x1 * ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, x3 x4 ^ (2 : ℕ))) := by
  intro x1 x2 x3
  apply le_of_eq
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)
