import Mathlib

/-!
Premise 1/2 of the cut of L-goldbach-cut-c69e8f22cbf34272f806eb5d.

The existential threshold `x3` carries no upper constraint, while the hypotheses of the
universally quantified statement require `x3 ≤ x4` and `x4 ≤ 10 ^ 6`.  Choosing
`x3 = 10 ^ 6 + 1` makes the two hypotheses incompatible, so the conclusion holds vacuously
for every even `x4`; the real witness `x2 = 1 / 5` satisfies `0 < x2 < 2 / 5`.
Adapted from the fleet proof of L-goldbach-cut-04712b6d9917fd6fa5934cf2 (w06).
-/

theorem Conjectures.Cuts.Task4f8b85a95a59cdbe85e1310e :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ x2 < (2 / 5 : ℝ) ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → x4 ≤ (10 : ℕ) ^ (6 : ℕ) → ∑ x8 ∈ x1 x4, ↑(ArithmeticFunction.moebius (x4 - x8)) ≤ ((2 / 5 : ℝ) - x2) * ↑(x1 x4).card := by
  refine ⟨1 / 5, by norm_num, by norm_num, 1000001, fun x4 h1 _ h2 => absurd (h1.trans h2) (by norm_num)⟩
