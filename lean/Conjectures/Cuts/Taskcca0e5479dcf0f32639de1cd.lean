import Mathlib

theorem Conjectures.Cuts.Taskcca0e5479dcf0f32639de1cd : (∀ B : ℕ, ∃ p : ℕ, B < p ∧ Nat.Prime p) := by
  intro B
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (B + 1)
  exact ⟨p, by omega, hpp⟩
