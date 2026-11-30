import Mathlib

namespace Conjectures.Cuts

theorem Task10503e8c2132332470e4c06e :
    ∀ (x1 : ℕ), (4 : ℕ) ≤ x1 → ∃ (x3 : ℕ), (1 : ℕ) ≤ x3 ∧ ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x1 ∧ x3 ≤ x1 := by
  intro x1 hx1
  refine ⟨1, le_rfl, ?_, ?_⟩
  · have h : ((2 : ℕ) ^ (1 : ℕ)) ^ (2 : ℕ) = 4 := by decide
    omega
  · omega

end Conjectures.Cuts
