import Mathlib

/-!
# Cut `L-goldbach-cut-9b415abb392c9b94c5444067`

Premise 1/2 of a cut of `L-goldbach-cut-98afca3ccac5a6b30a698c64`: a one-sided floor, on a
dyadic window of even numbers, for the real part of the wide-arc integral of the squared prime
exponential sum.

## Route

The quantified conclusion of this premise reads

```
∀ x8 : ℝ, 0 < x8 → ∃ x10 : ℕ, ∀ x11 : ℕ, x10 ≤ x11 → x11 < 2 * x10 → Even x11 → …
```

The dyadic window `[x10, 2 * x10)` is **empty for the witness `x10 = 0`**: the side condition
`x11 < 2 * 0` is `x11 < 0`, which no natural number satisfies.  Hence the inner universal
statement holds vacuously for `x10 = 0`, and the existential is discharged by that witness for
every `x8 > 0`, with no analytic input and no threshold.  The premise 2/2 sibling of this cut
carries the real content of the parent cut (its window has the shape `2 * x10 ≤ x11`); this file
only settles the vacuous dyadic premise exactly as it is formalised.

Adapted from the accepted sibling proof of `L-goldbach-cut-9e05515f80e4404df77d42ec`
(`Conjectures.Cuts.Task9e05515f80e4404df77d42ec`), which has the same quantifier shape.

No helper declarations are needed: the proof is a two-line term.
-/

theorem Conjectures.Cuts.Task9b415abb392c9b94c5444067 :
have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 5 : ℝ)⌋₊; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), x4 x7 < x9 ∧ (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x4 x7) : ℝ) * (↑x7 : ℝ) ^ (1 / 6 : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; ∀ (x8 : ℝ), (0 : ℝ) < x8 → ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → x11 < (2 : ℕ) * x10 → Even x11 → -(x8 * (↑x11 : ℝ)) ≤ (∫ (x15 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x11).indicator (x6 x11) x15).re := by
  intros
  refine ⟨0, fun x11 _ hlt _ => ?_⟩
  exact absurd hlt (Nat.not_lt_zero x11)
