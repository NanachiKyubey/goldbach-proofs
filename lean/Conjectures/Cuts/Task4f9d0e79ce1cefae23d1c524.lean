import Mathlib

/- The existential threshold x3 carries no upper constraint, while the hypotheses
require x3 ≤ x4 and x4 ≤ 10 ^ 6. Choosing x3 = 10 ^ 6 + 1 makes the two hypotheses
incompatible, so the universally quantified conclusion holds vacuously. -/
theorem Conjectures.Cuts.Task4f9d0e79ce1cefae23d1c524 :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → x4 ≤ (10 : ℕ) ^ (6 : ℕ) → ↑{x8 ∈ x1 x4 | ArithmeticFunction.cardFactors (x4 - x8) = (3 : ℕ) ∧ Squarefree (x4 - x8)}.card ≤ ((3 / 10 : ℝ) - x2) * ↑(x1 x4).card := by
  refine ⟨1, by norm_num, (10 : ℕ) ^ (6 : ℕ) + 1, ?_⟩
  intro x4 hx4 _ hle
  omega
