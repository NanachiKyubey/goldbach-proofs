import Mathlib

/-!
Premise 2/2 of the cut of L-goldbach-cut-9a36d10665c8c73aa181120c.

The hypothesis and the conclusion bind the same chain of definitions, with the
hypothesis's `x4` equal to the conclusion's `x5` and the remaining names shifted by
one.  Hence the first six conjuncts of the hypothesis are definitionally the
conclusion, and the last conjunct of the hypothesis is unused.
-/

theorem Conjectures.Cuts.Task9ffd845411bf00398935dcce :
    ∀ (x1 x2 : ℕ),   (have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.range x3 | Nat.Prime x4 ∧ x3 < (3 : ℕ) * x4 ∧ (3 : ℕ) * x4 < (2 : ℕ) * x3 ∧ (1 : ℕ) < x3 - x4 ∧ x3 < (x3 - x4).minFac ^ (5 : ℕ)};     x2 ∈ x3 x1) →     (have x4 : ℕ := x1 - x2;       have x5 : ℕ := x4.minFac;       have x6 : ℕ := (x4 / x5).minFac;       have x7 : ℕ := x4 / x5 / x6;       Nat.Prime x5 ∧ Nat.Prime x6 ∧ Nat.Prime x7 ∧ x5 < x6 ∧ x6 < x7 ∧ x5 * x6 * x7 = x4 ∧ (x5 * x6) ^ (12 : ℕ) ≤ x1 ^ (5 : ℕ)) →       have x5 : ℕ := x1 - x2;       have x6 : ℕ := x5.minFac;       have x7 : ℕ := (x5 / x6).minFac;       have x8 : ℕ := x5 / x6 / x7;       Nat.Prime x6 ∧ Nat.Prime x7 ∧ Nat.Prime x8 ∧ x6 < x7 ∧ x7 < x8 ∧ x6 * x7 * x8 = x5 := by
  intro x1 x2 _ h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
