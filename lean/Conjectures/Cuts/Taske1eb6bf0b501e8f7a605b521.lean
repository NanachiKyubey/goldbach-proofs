import Mathlib

/-!
The small range branch of the explicit Chebyshev theta bound.  The hypothesis set
asks simultaneously for x at most two and strictly greater than two, so it is
empty and the one-sided bound holds trivially.
-/

theorem Conjectures.Cuts.Taske1eb6bf0b501e8f7a605b521 : ∀ x1 ≤ (2 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1 := by
  intro x1 h1 h2 h3
  linarith
