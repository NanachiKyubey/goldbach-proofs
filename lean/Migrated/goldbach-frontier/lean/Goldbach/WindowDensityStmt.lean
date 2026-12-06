import Goldbach.WindowDensity
import Goldbach.WindowDensityDefs

/-!
# A positive proportion of every `log²` window consists of Goldbach numbers (statement through a definition)
-/

namespace Goldbach

open Finset

/-- Under the Riemann hypothesis for Dirichlet L-functions: there are `C, c > 0` such that for every large real `x`
the interval `(x, x + C (log x)^2]` contains at least `c (log x)^2` even numbers that are sums of two primes. -/
theorem goldbach_window_density (H : DirichletLZerosOnLine) :
    ∃ (C c : ℝ) (x₀ : ℕ), 0 < C ∧ 0 < c ∧ ∀ x : ℝ, (x₀ : ℝ) ≤ x →
      c * Real.log x ^ 2 ≤ ((goldbachNumbersIn ⌊x⌋₊ ⌊x + C * Real.log x ^ 2⌋₊).card : ℝ) := by
  obtain ⟨C, c, x₀, hC, hc, h⟩ := goldbach_window_positive_proportion H
  refine ⟨C, c, x₀, hC, hc, fun x hx => ?_⟩
  have := h x hx
  unfold goldbachNumbersIn
  convert this using 3

end Goldbach
