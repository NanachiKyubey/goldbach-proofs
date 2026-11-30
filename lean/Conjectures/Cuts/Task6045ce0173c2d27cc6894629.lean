import Mathlib

namespace Conjectures.Cuts

theorem Task6045ce0173c2d27cc6894629 :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → (0 : ℝ) < Real.log ↑x1 ^ (2 : ℕ)) ∧
      ∀ (x1 : ℕ), (0 : ℤ) ≤ ↑x1 := by
  refine ⟨fun x1 hx1 => ?_, fun x1 => Nat.cast_nonneg x1⟩
  have hx1' : (1 : ℝ) < (x1 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hx1)
  exact sq_pos_of_pos (Real.log_pos hx1')

end Conjectures.Cuts
