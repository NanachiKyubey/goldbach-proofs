import Mathlib

namespace Conjectures.Cuts.Task87fb9d898dbdbc19653d0849_aux

end Conjectures.Cuts.Task87fb9d898dbdbc19653d0849_aux

theorem Conjectures.Cuts.Task87fb9d898dbdbc19653d0849 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → (8 : ℕ) < x2 → (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card := by
  refine ⟨1001, ?_⟩
  intro x2 hx1 hx2 _
  omega
