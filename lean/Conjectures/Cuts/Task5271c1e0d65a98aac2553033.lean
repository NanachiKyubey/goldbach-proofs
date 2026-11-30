import Mathlib
import Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34

theorem Conjectures.Cuts.Task5271c1e0d65a98aac2553033 : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → Even x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)) ∧ x7 ≤ x6) := by
  obtain ⟨N, hN⟩ := Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34
  refine ⟨N, fun n hn _ he => ?_⟩
  obtain ⟨p, q, a, hp, hq, hsum⟩ := hN n hn he
  rcases le_total q p with hle | hle
  · exact ⟨p, q, hp, hq, a, hsum, hle⟩
  · exact ⟨q, p, hq, hp, a, by rw [Nat.add_comm q p]; exact hsum, hle⟩
