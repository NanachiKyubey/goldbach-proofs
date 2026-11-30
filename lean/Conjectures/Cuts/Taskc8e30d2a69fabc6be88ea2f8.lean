import Mathlib

theorem Conjectures.Cuts.Taskc8e30d2a69fabc6be88ea2f8 : (∀ (x1 : ℕ), x1 = (0 : ℕ) → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (132301 : ℕ) < x4 ^ (100000 : ℕ)) := by
  intro x1 hx1
  refine ⟨24, 577, by omega, ?_, ?_, ?_⟩
  · norm_num
  · exact dvd_rfl
  · calc (24 : ℕ) ^ 132301
        < 24 ^ (2 * 100000) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ = (24 ^ 2) ^ 100000 := by rw [Nat.pow_mul]
      _ < 577 ^ 100000 := Nat.pow_lt_pow_left (by omega) (by omega)
