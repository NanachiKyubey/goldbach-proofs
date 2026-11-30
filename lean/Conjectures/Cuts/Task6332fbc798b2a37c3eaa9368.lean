import Mathlib
import Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34

theorem Conjectures.Cuts.Task6332fbc798b2a37c3eaa9368 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (1000 : ℕ) < x2 → Even x2 →
      ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧
        ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)) ∧ x6 ≤ x7 := by
  obtain ⟨N, hN⟩ := Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34
  refine ⟨N, fun n hn _ heven => ?_⟩
  obtain ⟨p, q, e, hp, hq, heq⟩ := hN n hn heven
  by_cases hle : p ≤ q
  · exact ⟨p, q, hp, hq, e, heq, hle⟩
  · exact ⟨q, p, hq, hp, e, by omega, by omega⟩
