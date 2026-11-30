import Mathlib

/-!
# Cut `L-goldbach-cut-9325b2cc3a5a0f261cea14d4`

Premise 1/2 of `L-goldbach-cut-8a73d1c81446287ec44b6c48`: a lower bound for the
block-wise reflected prime-log covariance sum on the dyadic scale `2 ^ x3`.

The statement as quantified is
`have x1 := ...; ∃ x2, ∀ x3 ≥ x2, x3 ≤ 10 ^ 12 → ...`.
The range condition `x3 ≤ 10 ^ 12` is incompatible with `x3 ≥ 10 ^ 12 + 1`, so the
witness `x2 = 10 ^ 12 + 1` makes the universal statement vacuously true: there is no
admissible instance, and the conclusion holds for every instance there is.

Adapted from the accepted proofs of the sibling cuts
`L-goldbach-cut-6b1fa35c4a02c2aafdc2237e`, `L-goldbach-cut-7452db957cd843846d3dc80a`
and `L-goldbach-cut-71d218d4c9e8e0d136cf6205`, which use the same quantifier shape
(`∀ x ≥ x1, x ≤ C → ...`).
-/

theorem Conjectures.Cuts.Task9325b2cc3a5a0f261cea14d4 :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℕ),   ∀ x3 ≥ x2,     x3 ≤ (10 : ℕ) ^ (12 : ℕ) →       have x6 : ℕ := (2 : ℕ) ^ x3;       have x7 : ℕ := (2 : ℕ) ^ (x3 - x3 / (4 : ℕ));       have x8 : ℕ := (2 : ℕ) ^ (x3 / (4 : ℕ) - (3 : ℕ));       have x9 : ℕ → ℕ → ℕ := fun (x9 x10 : ℕ) => x6 / (2 : ℕ) + x9 * x7 + x10;       have x10 : ℕ → ℕ → ℝ := fun (x10 x11 : ℕ) => x1 (x9 x10 x11);       have x11 : ℕ → ℕ → ℝ := fun (x11 x12 : ℕ) => x1 (x6 - x9 x11 x12);       -↑x6 / (128 : ℝ) ≤ ∑ x12 ∈ Finset.range x8, (∑ x13 ∈ Finset.range x7, ∑ x14 ∈ Finset.range x7, if x14 ≤ x13 then (0 : ℝ) else (x10 x12 x13 - x10 x12 x14) * (x11 x12 x13 - x11 x12 x14)) / ((2 : ℝ) * ↑x7) := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x3 hx3 hle
  exact absurd hle (by omega)
