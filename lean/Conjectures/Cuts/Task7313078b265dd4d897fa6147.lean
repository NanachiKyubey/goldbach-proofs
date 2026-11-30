import Mathlib

namespace Conjectures.Cuts

/-- Restoring a zero difference: for reals `A`, `B`, `A - B ≤ 0` implies `A ≤ B`,
since `A ≤ B` is `A - B ≤ 0` rearranged. -/
theorem Task7313078b265dd4d897fa6147 :
    ∀ (x1 x2 : ℝ), x1 - x2 ≤ (0 : ℝ) → x1 ≤ x2 := by
  intro x1 x2 h
  linarith

end Conjectures.Cuts
