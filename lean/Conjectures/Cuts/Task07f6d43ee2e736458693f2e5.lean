import Mathlib

/-!
# Cut `L-goldbach-cut-07f6d43ee2e736458693f2e5`

Premise 1/2 of a cut of `L-goldbach-cut-11776d1bdfc86a939720139b` (route
`wide-arc-signed-remainder`, program `correlation`).

## Route

The quantified conclusion of this premise reads

```
∀ x9 : ℝ, 0 < x9 → ∃ x11 : ℕ, ∀ x12 : ℕ, x11 ≤ x12 → x12 ≤ 1000000 → Even x12 → …
```

The witness window is **empty for `x11 = 1000001`**: the two side conditions
`1000001 ≤ x12` and `x12 ≤ 1000000` cannot hold simultaneously for a natural number.
Hence the inner universal statement holds vacuously for that witness, and the
existential is discharged for every `x9 > 0` with no analytic input and no threshold.

The premise 2/2 sibling of this cut carries the real content of the parent cut (there the
range of `x12` is unbounded, so the arcs, the major-arc model and the signed remainder
estimate of `Conjectures.Goldbach.FrontierMedcoreModelFloor` are needed); this file only
settles the bounded-range premise exactly as it is formalised.

Adapted from the accepted sibling proof of `L-goldbach-cut-9b415abb392c9b94c5444067`
(`Conjectures.Cuts.Task9b415abb392c9b94c5444067`), which has the same quantifier shape
(a vacuous witness window), with the window `[x10, 2 * x10)` replaced by the initial
segment `x12 ≤ 1000000` above a free threshold.

No helper declarations are needed: the proof is a two-line term.
-/

theorem Conjectures.Cuts.Task07f6d43ee2e736458693f2e5 :
have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 5 : ℝ)⌋₊; have x6 : ℕ → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℝ) => x3 x6 x1 x7 ^ (2 : ℕ) * x2 (-(↑x6 : ℝ) * x7); have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), x4 x7 < x9 ∧ (1 : ℕ) ≤ x9 ∧ x9 ≤ x5 x7 ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x4 x7) : ℝ) * (↑x7 : ℝ) ^ (1 / 6 : ℝ) / ((↑x9 : ℝ) * (↑x7 : ℝ))}; have x8 : ℕ → ℂ := fun (x8 : ℕ) => ∑ x9 ∈ Finset.Ioc (x4 x8) (x5 x8), ∑ x10 ∈ Finset.range (x9 + (1 : ℕ)) with x10.Coprime x9, ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), ({x12 : ℝ | |x12 - (↑x10 : ℝ) / (↑x9 : ℝ)| ≤ (↑(x4 x8) : ℝ) * (↑x8 : ℝ) ^ (1 / 6 : ℝ) / ((↑x9 : ℝ) * (↑x8 : ℝ))} ∩ Set.Ioc (0 : ℝ) (1 : ℝ)).indicator (fun (x12 : ℝ) => ((↑((ArithmeticFunction.moebius : ℕ → ℤ) x9) : ℂ) / (↑x9.totient : ℂ) * ∑ x13 ∈ Finset.range (x8 + (1 : ℕ)), x2 ((↑x13 : ℝ) * (x12 - (↑x10 : ℝ) / (↑x9 : ℝ)))) ^ (2 : ℕ) * x2 (-(↑x8 : ℝ) * x12)) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ (x12 : ℕ), x11 ≤ x12 → x12 ≤ (1000000 : ℕ) → Even x12 → -(x9 * (↑x12 : ℝ)) ≤ ((∫ (x16 : ℝ) in (0 : ℝ)..(1 : ℝ), (x7 x12).indicator (x6 x12) x16) - x8 x12).re := by
  intros
  refine ⟨1000001, fun x12 hlo hhi _ => ?_⟩
  omega
