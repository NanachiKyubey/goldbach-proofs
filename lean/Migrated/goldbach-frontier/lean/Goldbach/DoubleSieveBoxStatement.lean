import Goldbach.DoubleSieveDefs

/-!
# Double sieve, module B: the repaired statement of `ds_box_window`

The frozen `ds_box_window` (`Goldbach/DoubleSieveDefs.lean`, unchanged) is false for `3 ≤ X ≤ 181`.
There `sr2Z X dsTheta = 2`, so the box hypothesis `sr2Z ≤ lo i + 1` allows `lo i = 1 + ε`; for the
principal character the continuous side `dsBoxCont` then contains
`∫_{1+ε} dt / log t ≥ log (0.01 / ε)`, which is unbounded as `ε → 0`, while the count is bounded.
Example: `X = 100`, `d = 1`, `h = 1`, `χ = 1`, `lo ≡ 1 + ε`, `hi ≡ 100`: the term `s = 12` is
`(dsBoxCont 13 - dsBoxCont 12)² ≥ (0.37 · log (0.01 / ε) ^ 4)²` (13 is prime, so the count is `0`).

`ds_box_window_fixed` is the frozen statement with one more hypothesis,
`(χ = 1 → ∀ i, 2 ≤ lo i)`. For `182 ≤ X` it follows from the box hypothesis (`sr2Z ≥ 3`).
It is proved in `Goldbach/DoubleSieveBox.lean` (`ds_box_window_fixed_of`). This file contains only the
statement, so that module V can take it as a hypothesis in place of `ds_box_window`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

/-- **B, repaired.** `ds_box_window` with the hypothesis `(χ = 1 → ∀ i, 2 ≤ lo i)`: for the
principal character the box starts at `2` or above. -/
def ds_box_window_fixed : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X dsTheta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0))

end Goldbach
