import Mathlib

/- The existential threshold x1 carries no upper constraint, while the hypotheses of the
universally quantified statement require x1 ≤ x2 and x2 ≤ 1000000. Choosing
x1 = 1000001 makes the two hypotheses incompatible, so the conclusion holds vacuously
for every even x2.
Adapted from the fleet proof of L-goldbach-cut-b7a744f4a6da73e2ae276daf (w141). -/
theorem Conjectures.Cuts.Task2854c0f49f87313e15d29682 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000000 : ℕ) → Even x2 → ↑{x6 ∈ {x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)} | ArithmeticFunction.cardFactors (x2 - x6) = (3 : ℕ) ∧ Squarefree (x2 - x6)}.card ≤ (19 / 100 : ℝ) * ↑{x6 ∈ Finset.range x2 | Nat.Prime x6 ∧ x2 < (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 < (2 : ℕ) * x2 ∧ (1 : ℕ) < x2 - x6 ∧ x2 < (x2 - x6).minFac ^ (5 : ℕ)}.card := by
  refine ⟨1000001, fun x2 h1 h2 _ => absurd (h1.trans h2) (by norm_num)⟩
