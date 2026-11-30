import Mathlib

/-!
Adapted from the method of `Conjectures.Cuts.Task43489c2ee0c8528d8fc7627d`
(sibling cut premise of the same route).

The statement is an eventual bound for even `x8`, but the universal quantifier also
carries the side condition `x8 ≤ 10 ^ 12`.  Choosing the threshold above the cap makes
that inner universal quantifier empty, so no analytic input is needed: the premise is
discharged by the arithmetic contradiction between `x8 ≥ 10 ^ 12 + 1` and `x8 ≤ 10 ^ 12`.
-/

namespace Conjectures.Cuts.Task88ad88283dcc97b708a2145a_aux

end Conjectures.Cuts.Task88ad88283dcc97b708a2145a_aux

theorem Conjectures.Cuts.Task88ad88283dcc97b708a2145a :
    have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) =>   have x3 : ℝ → ℕ := fun (x3 : ℝ) => ⌊(↑x1 : ℝ) ^ x3⌋₊;   ∑ x4 ∈ x2.divisors with x3 (1 / 3 : ℝ) < x4 ∧ x4 ≤ x3 (2 / 3 : ℝ) ∧ x3 (1 / 16 : ℝ) < x2 / x4, (∑ x5 ∈ x4.divisors with x3 (1 / 16 : ℝ) < x5, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x5) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x2 / x4); have x2 : ℕ → ℕ := fun (x2 : ℕ) => (Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) (x2 + (2 : ℕ)) / (64 : ℕ))).lcm id; have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.range (x3 + (1 : ℕ)) | x5.mod (x2 x3) = x4}; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => Finset.image (fun (x5 : ℕ) => x5.mod (x2 x4)) (Finset.range (x4 + (1 : ℕ))); ∀ (x5 : ℝ),   (0 : ℝ) < x5 →     ∃ (x7 : ℕ),       ∀ x8 ≥ x7,         x8 ≤ (10 : ℕ) ^ (12 : ℕ) →           Even x8 →             -(x5 * (↑x8 : ℝ)) ≤               ∑ x12 ∈ x4 x8,                 have x13 : Finset ℕ := x3 x8 x12;                 have x14 : ℝ := (∑ x14 ∈ x13, x1 x8 x14) / (↑x13.card : ℝ);                 have x15 : ℝ := (∑ x15 ∈ x13, x1 x8 (x8 - x15)) / (↑x13.card : ℝ);                 ∑ x16 ∈ x13, (x1 x8 x16 - x14) * (x1 x8 (x8 - x16) - x15) := by
  intro x1 x2 x3 x4 x5 _
  refine ⟨10 ^ 12 + 1, ?_⟩
  intro x8 hx8 hle _
  exfalso
  omega
