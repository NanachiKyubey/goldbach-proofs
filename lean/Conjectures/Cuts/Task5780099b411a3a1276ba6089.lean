import Mathlib

/-!
Premise 1/2 of the cut L-goldbach-cut-a02b1e66c58ae8104e91f54a.

The assertion is `∀ ε > 0, ∃ N, ∀ n ≥ N, n ≤ 10^12 → Even n →
|I(n)| ≤ ε n`, where `I` is the major-arc-shifted correlation integral built
from the dyadic-matrix coefficient family.  The threshold `N` is existential and
unconstrained from above, while the range of `n` is capped at `10^12`; taking
`N = 10^12 + 1` makes the two range hypotheses `N ≤ n` and `n ≤ 10^12`
contradictory, so the bound holds vacuously for every `ε > 0` (in particular
without any analytic estimate).  Adapted from the fleet proofs of
L-goldbach-cut-4ed43e9a89204f58f637d0d9
(`Conjectures.Cuts.Task4ed43e9a89204f58f637d0d9`) and
L-goldbach-cut-61461e7d8f3db914b5bfc66f, same route and same shape.
-/

theorem Conjectures.Cuts.Task5780099b411a3a1276ba6089 :
    ∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         x4 ≤ (10 : ℕ) ^ (12 : ℕ) →           Even x4 →             have x8 : ℝ → ℕ := fun (x8 : ℝ) => ⌊(↑x4 : ℝ) ^ x8⌋₊;             have x9 : ℕ := x8 (1 / 16 : ℝ);             have x10 : ℕ := x8 (1 / 3 : ℝ);             have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ x11.divisors with x8 (1 / 4 : ℝ) < x12 ∧ x12 ≤ x10 ∧ x9 < x11 / x12, (∑ x13 ∈ x12.divisors with x9 < x13, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x13) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x11 / x12);             have x12 : ℝ → ℂ := fun (x12 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x12) : ℂ) * Complex.I);             have x13 : ℝ → ℂ := fun (x13 : ℝ) => ∑ x14 ∈ Finset.range (x4 + (1 : ℕ)), (↑(x11 x14) : ℂ) * x12 ((↑x14 : ℝ) * x13);             have x14 : ℝ → ℂ := fun (x14 : ℝ) => x13 x14 * x13 x14 * x12 (-(↑x4 : ℝ) * x14);             have x15 : ℝ → ℂ := {x15 : ℝ | ∃ (x16 : ℕ) (x17 : ℕ), (1 : ℕ) ≤ x16 ∧ x16 ≤ x10 ∧ x17 ≤ x16 ∧ x17.Coprime x16 ∧ |x15 - (↑x17 : ℝ) / (↑x16 : ℝ)| ≤ (↑((256 : ℕ) * x10 * Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x16 : ℝ) * (↑x4 : ℝ))}ᶜ.indicator fun (x15 : ℝ) => (1 : ℂ);             have x16 : ℝ := (1 / 2 : ℝ);             |(∫ (x17 : ℝ) in (0 : ℝ)..x16, (x15 x17 + x15 (x17 + x16)) * (x14 x17 + x14 (x17 + x16))).re| ≤ x1 * (↑x4 : ℝ) := by
  intro x1 _
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, fun x4 h1 h2 _ => ?_⟩
  exact absurd h1 (Nat.not_le.mpr (h2.trans_lt (Nat.lt_succ_self _)))
