import Mathlib
import Conjectures.JoshiAbc.HeightBridge

namespace Conjectures.Cuts

/-- Nonnegativity restoration: for reals `A`, `B`, `C`, `0 ≤ A - B + C` implies
`-C ≤ A - B`, since `-C ≤ A - B` is `0 ≤ A - B + C` rearranged. -/
theorem Task1fcf2f9759ed6246e4da1a70 :
    ∀ (x1 x2 x3 : ℝ), (0 : ℝ) ≤ x1 - x2 + x3 → -x3 ≤ x1 - x2 := by
  intro x1 x2 x3 h
  linarith

end Conjectures.Cuts
