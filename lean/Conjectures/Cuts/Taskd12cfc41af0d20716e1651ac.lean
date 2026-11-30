import Mathlib
import Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34

-- Specialize the verified qualitative six-power representation to 4k+2.
theorem Conjectures.Cuts.Taskd12cfc41af0d20716e1651ac : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → Nat.mod x2 (4 : ℕ) = (2 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (6 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) := by
  obtain ⟨bound, hAll⟩ := Conjectures.Cuts.Task20c84ec9385d1d3d93b0cb34
  refine ⟨bound, ?_⟩
  intro n hn he _
  obtain ⟨p, q, powers, hp, hq, hsum⟩ := hAll n hn he
  exact ⟨p, q, hp, hq, powers, hsum⟩
