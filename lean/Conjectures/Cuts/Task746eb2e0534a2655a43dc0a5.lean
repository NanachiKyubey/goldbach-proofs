import Mathlib

namespace Conjectures.Cuts

/-- Coefficient into the logarithm: for a real `e` and a natural `r ≥ 1`,
`(2e)·log r = e·log (r^2)`. -/
theorem Task746eb2e0534a2655a43dc0a5 :
    ∀ (x1 : ℝ) (x2 : ℕ), (1 : ℕ) ≤ x2 →
      (2 : ℝ) * x1 * Real.log ↑x2 = x1 * Real.log ↑(x2 ^ (2 : ℕ)) := by
  intro x1 x2 _
  have hpow : ((x2 ^ (2 : ℕ) : ℕ) : ℝ) = ((x2 : ℝ)) ^ (2 : ℕ) := by
    push_cast
    ring
  rw [hpow, Real.log_pow]
  ring

end Conjectures.Cuts
