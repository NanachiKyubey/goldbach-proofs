import Mathlib

theorem Conjectures.Cuts.Task8b0920c50fee060471d83aa1 : (∀ (x1 : ℕ), x1 = (0 : ℕ) → ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ Nat.Prime x4 ∧ x4 ∣ x3 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (1323 : ℕ) < x4 ^ (1000 : ℕ)) := by
  intro B hB
  subst B
  refine ⟨1, 2, ?_, ?_, ?_, ?_⟩ <;> norm_num
