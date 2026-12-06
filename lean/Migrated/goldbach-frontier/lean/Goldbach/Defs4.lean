import Goldbach.Defs2

/-!
# Goldbach: the two additive-combinatorial statements behind `DenseProgressionFromEnergy`

Both are published theorems.  They are stated here as targets for formalization; nothing in
this file is proved.

Imports Mathlib only.
-/

namespace Goldbach

open Finset
open scoped Classical Pointwise

/-- Balog–Szemerédi–Gowers in energy form, for finite sets of integers: if
`E(A) ≥ |A|³ / K` then some `B ⊆ A` has `|B| ≥ |A| / K^c` and `|B − B| ≤ K^c |B|`. -/
def BSGStatement : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (A : Finset ℤ) (K : ℝ), A.Nonempty → 2 ≤ K →
    ((A.card : ℝ)) ^ 3 ≤ K * (Finset.addEnergy A A : ℝ) →
    ∃ B : Finset ℤ, B ⊆ A ∧ B.Nonempty ∧
      (A.card : ℝ) ≤ K ^ c * (B.card : ℝ) ∧ (((B - B).card : ℝ)) ≤ K ^ c * (B.card : ℝ)

/-- A quasi-polynomial Bogolyubov–Ruzsa statement, in the weak form needed here: if
`|B − B| ≤ D |B|` then `2B − 2B` contains a homogeneous arithmetic progression
`{j d : |j| ≤ L}` with `log |B| ≤ C (1 + log D)^C (1 + log (2L + 1))`.

It follows from Sanders, *On the Bogolyubov–Ruzsa lemma*, Analysis & PDE 5 (2012),
Theorem 1.1 (take the longest side of the proper coset progression). -/
def LongProgressionStatement : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (B : Finset ℤ) (D : ℝ), B.Nonempty → 1 ≤ D →
    (((B - B).card : ℝ)) ≤ D * (B.card : ℝ) →
    ∃ (d : ℤ) (L : ℕ), (L = 0 ∨ d ≠ 0) ∧
      (∀ j : ℤ, |j| ≤ (L : ℤ) → j * d ∈ (B + B) - (B + B)) ∧
      Real.log (B.card : ℝ) ≤ C * (1 + Real.log D) ^ C * (1 + Real.log (2 * (L : ℝ) + 1))

end Goldbach
