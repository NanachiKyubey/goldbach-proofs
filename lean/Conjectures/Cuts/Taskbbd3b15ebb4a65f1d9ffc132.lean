import Mathlib

namespace Conjectures.Cuts

/-- Small range: for every B at most 20 there is a larger twin-prime pair. The uniform witness
is x3 = 29, whose shift 31 is also prime. -/
theorem Taskbbd3b15ebb4a65f1d9ffc132 :
    ∀ x1 ≤ (20 : ℕ), ∃ (x3 : ℕ), x1 < x3 ∧ Nat.Prime x3 ∧ Nat.Prime (x3 + (2 : ℕ)) := by
  intro x1 hx1
  refine ⟨29, by omega, ?_, ?_⟩
  · decide
  · decide

end Conjectures.Cuts
