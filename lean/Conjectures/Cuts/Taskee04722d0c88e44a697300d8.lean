import Mathlib

namespace Conjectures.Cuts.Taskee04722d0c88e44a697300d8_aux

end Conjectures.Cuts.Taskee04722d0c88e44a697300d8_aux

theorem Conjectures.Cuts.Taskee04722d0c88e44a697300d8 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (2000000000000 : ℕ) → (10 : ℕ) ^ (12 : ℕ) < x2 → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ x6 + x7 = (2 : ℕ) * x2 ^ (6 : ℕ) := by
  refine ⟨2000000000001, ?_⟩
  intro x2 hx1 hx2 _
  omega
