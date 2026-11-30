import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cut of `L-goldbach-cut-fc99b64fc4d76bb790caf42c`

The frozen child is the one-sided Chebyshev upper bound on `[10^10, 10^12]`.  The published
zero tables are tabulated decade by decade, so the range splits at `10^11` into the two
decimal blocks `[10^10, 10^11]` and `(10^11, 10^12]`, which are checked separately.  This cut
states the two blocks as closed propositions and reassembles the frozen range.
-/

-- child 1 zh: 下块 [10^10, 10^11] 上 ψ(x1) − x1 ≤ 0.94√x1。
-- child 1 en: The block [10^10, 10^11]: psi(x1) - x1 <= 0.94 sqrt(x1).
-- child 2 zh: 上块 (10^11, 10^12] 上 ψ(x1) − x1 ≤ 0.94√x1。
-- child 2 en: The block (10^11, 10^12]: psi(x1) - x1 <= 0.94 sqrt(x1).

theorem Conjectures.Cuts.Cut0c64475a78f95eb499a6db28
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (11 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (11 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 hxlo hxhi
  by_cases hblock : x1 ≤ (10 : ℝ) ^ (11 : ℕ)
  · exact h₁ x1 hxlo hblock
  · exact h₂ x1 (by linarith) hxhi
