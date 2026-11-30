import Mathlib

open Real

theorem Conjectures.Cuts.Cut20b34585ebb91b74d3f5a84c
    (c1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (7 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (c2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (7 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x hx1 hx2
  by_cases h : x ≤ (10 : ℝ) ^ (7 : ℕ)
  · exact c1 x hx1 h
  · exact c2 x (le_of_lt (not_le.mp h)) hx2
