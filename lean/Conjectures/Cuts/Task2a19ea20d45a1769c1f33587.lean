import Mathlib

theorem Conjectures.Cuts.Task2a19ea20d45a1769c1f33587 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → (↑(x3 / (2 : ℕ)) + (1 : ℝ)) ^ ((4 / 7 : ℝ) + x1) ≤ ↑x3 ^ ((4 / 7 : ℝ) + x1)) := by
  intro x1 hx1 x3 hx3
  apply Real.rpow_le_rpow
  · positivity
  · have hlt : x3 / 2 < x3 := Nat.div_lt_self (by omega) (by norm_num)
    have h : x3 / 2 + 1 ≤ x3 := by omega
    exact_mod_cast h
  · linarith
