import Mathlib

theorem Conjectures.Cuts.Taskde79ea15d477259612cb7238 : (∀ (x1 : ℕ), x1 = (0 : ℕ) → ∃ (x3 : ℕ) (x4 : ℕ) (x5 : ℕ), x1 < x3 ∧ x3 ≤ x4 ∧ x4 ≤ (2 : ℕ) * x3 ∧ Nat.Prime x5 ∧ x5 ∣ x4 ^ (2 : ℕ) + (1 : ℕ) ∧ x3 ^ (13231 : ℕ) < x5 ^ (10000 : ℕ)) := by
  intro X hX
  subst X
  refine ⟨1, 1, 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
