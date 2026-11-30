import Mathlib
import Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34

theorem Conjectures.Cuts.Task04c3953c82beae04df1b7b15 :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x5 ≤ x6) := by
  have root : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) := by
    obtain ⟨N, hN⟩ := Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34
    refine ⟨N, fun n hn he => ?_⟩
    obtain ⟨p, q, a, hp, hq, ha⟩ := hN n hn he
    exact ⟨p, q, hp, hq, a, ha⟩
  obtain ⟨N, hN⟩ := root
  refine ⟨N, fun n hn => ?_⟩
  intros
  obtain ⟨p, q, hp, hq, a, ha⟩ := hN n hn (by assumption)
  rcases le_total p q with h | h
  · exact ⟨p, q, hp, hq, a, ⟨ha, h⟩⟩
  · exact ⟨q, p, hq, hp, a, ⟨by rw [ha]; ring, h⟩⟩
