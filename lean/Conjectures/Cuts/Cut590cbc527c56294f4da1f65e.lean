import Mathlib

theorem Conjectures.Cuts.Cut590cbc527c56294f4da1f65e
    (h1 : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), x2 ≤ (2 : ℕ) ^ (65 : ℕ) → ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) ≤ (139 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)))
    (h2 : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), (2 : ℕ) ^ (65 : ℕ) < x2 → ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) ≤ (139 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ))) :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) ≤ (139 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ ∃ (x8 : Fin (12 : ℕ) → ℕ), x2 = x6 + x7 + ∑ x9 : Fin (12 : ℕ), (2 : ℕ) ^ (x8 x9 + (1 : ℕ)) := by
  intro hgrh x2 hB heven hlog
  by_cases hx : x2 ≤ (2 : ℕ) ^ (65 : ℕ)
  · exact h1 hgrh x2 hx hB heven hlog
  · exact h2 hgrh x2 (lt_of_not_ge hx) hB heven hlog
