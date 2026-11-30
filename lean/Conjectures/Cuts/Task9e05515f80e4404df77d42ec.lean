import Mathlib

/-!
# Cut `L-goldbach-cut-9e05515f80e4404df77d42ec`

Premise 1/2 of a cut of `L-goldbach-cut-11776d1bdfc86a939720139b`: the dyadic part of the
one-sided floor for the difference between the middle-band wide-arc integral of the prime
exponential sum and its Ramanujan--Fejér model.

## Route

The quantified conclusion of this premise reads

```
∀ x9 : ℝ, 0 < x9 → ∃ x11 : ℕ, ∀ x12 : ℕ, x11 ≤ x12 → x12 < 2 * x11 → Even x12 → …
```

The dyadic window `[x11, 2 * x11)` is **empty for the witness `x11 = 0`**: `x12 < 2 * 0`
is `x12 < 0`, which no natural number satisfies.  So the inner universal statement holds
vacuously for `x11 = 0`, and the existential is discharged by that witness, for every
`x9 > 0`, with no analytic input and no threshold.  The premise 2/2 sibling
(`L-goldbach-cut-aadd47e748c50d0ae369f93d`, tail `2 * x11 ≤ x12`) carries the real content
of the parent cut; this file only settles the vacuous dyadic premise as it is formalised.

No helper declarations are needed: the proof is a two-line term.
-/

theorem Conjectures.Cuts.Task9e05515f80e4404df77d42ec :
have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 5 : ℝ)⌋₊; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), x4 x7 < x9 ∧ (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x4 x7) : ℝ) * (↑x7 : ℝ) ^ (1 / 6 : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → ℂ := fun (x8 : ℕ) => ∑ x9 ∈ Finset.Ioc (x4 x8) (x5 x8), ∑ x10 ∈ Finset.range (x9 + (1 : ℕ)) with x10.Coprime x9, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x12 : ℝ | |x12 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x4 x8) : ℝ) * (↑x8 : ℝ) ^ (1 / 6 : ℝ) / ((↑x9 : ℝ) * (↑x8 : ℝ))} ∩ Set.Ioc (0 : ℝ) (1 : ℝ)).indicator (fun (x12 : ℝ) => ((↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℂ) / (↑x9.totient : ℂ) * ∑ x13 ∈ Finset.range (x8 + (1 : ℕ)), x2 ((↑x13 : ℝ) * (x12 - (↑x10 : ℝ) / (↑x9 : ℝ)))) ^ (2 : ℕ) * x2 (-(↑x8 : ℝ) * x12)) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → x12 < (2 : ℕ) * x11 → Even x12 → -(x9 * (↑x12 : ℝ)) ≤ ((∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x12).indicator (x6 x12) x16) - x8 x12).re := by
  intros
  refine ⟨0, fun x12 _ hlt _ => ?_⟩
  exact absurd hlt (Nat.not_lt_zero x12)
