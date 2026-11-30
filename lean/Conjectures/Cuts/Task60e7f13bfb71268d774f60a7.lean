import Mathlib

/-!
# Cut `L-goldbach-cut-60e7f13bfb71268d774f60a7`

Premise 1/2 of the cut `L-goldbach-cut-16532aa2f1447a9534adc137`.

Method.  The threshold `x6` is existentially quantified after `x1`, `x2`, `x3`, and the universal
quantifier over `x7` carries the two side conditions `x6 ≤ x7` and `x7 < 2 * x6`.  Take the
witness `x6 = 0`: then `2 * x6 = 0`, so the condition `x7 < 0` is impossible for a natural number
`x7`, and the body of the universal quantifier is vacuously true for every `x7`.  Hence no
property of the counted set (a filter of `Finset.Ico (x7 / 2) (2 * x7)`) is needed, and the
hypotheses `0 < x2`, `0 < x3` and the function `x1` are unused.

No Goldbach, sieve or prime-distribution input is used.  Self-contained (Mathlib only).
-/

theorem Conjectures.Cuts.Task60e7f13bfb71268d774f60a7 :
    ∀ (x1 : ℕ → ℕ) (x2 x3 : ℝ), (0 : ℝ) < x2 → (0 : ℝ) < x3 → ∃ (x6 : ℕ), ∀ (x7 : ℕ), x6 ≤ x7 → x7 < (2 : ℕ) * x6 → Even x7 → ↑{x11 ∈ Finset.Ico (x7 / (2 : ℕ)) ((2 : ℕ) * x7) | Even x11 ∧ ↑(x1 x11) < x2 * ↑x7 / Real.log ↑x7 ^ (2 : ℕ)}.card ≤ x3 * ↑x7 ^ (37 / 50 : ℝ) := by
  intro x1 x2 x3 _ _
  refine ⟨0, ?_⟩
  intro x7 _ hx7
  omega
