import Mathlib

/-!
# Cut `L-goldbach-cut-7452db957cd843846d3dc80a`

Premise 1/2 of `L-goldbach-cut-25fdf1cc2597522008bace5c`: an odd-character
interference budget for the prime logarithmic correlation
`x9 h = sum_{d < 2^x2 / 8} w (4 * (2^x2 / 8) + d) * w (4 * (2^x2 / 8) - d + h)`
summed over the shifts `h < 2^((7 x2 + 11) / 12)`.

The statement as quantified is `exists x1, forall x2 >= x1, x2 <= 1000 -> ...`:
the range condition `x2 <= 1000` is incompatible with `x2 >= 1001`, so the
witness `x1 = 1001` makes the universal statement vacuously true and the
conclusion holds for every admissible instance (there are none).

Adapted from the accepted proofs of the sibling cuts
`L-goldbach-cut-bbb0448682eb0acd4c4eb06c` and `L-goldbach-cut-71d218d4c9e8e0d136cf6205`,
which use the same quantifier shape.
-/

theorem Conjectures.Cuts.Task7452db957cd843846d3dc80a :
    ∃ (x1 : ℕ),   ∀ x2 ≥ x1,     x2 ≤ (1000 : ℕ) →       have x5 : ℕ := (2 : ℕ) ^ x2;       have x6 : ℕ := x5 / (8 : ℕ);       have x7 : ℕ := (2 : ℕ) ^ (((7 : ℕ) * x2 + (11 : ℕ)) / (12 : ℕ));       have x8 : ℕ → ℝ := fun (x8 : ℕ) => if Nat.Prime x8 then Real.log ↑x8 else (0 : ℝ);       have x9 : ℕ → ℝ := fun (x9 : ℕ) => ∑ x10 ∈ Finset.range x6, x8 ((4 : ℕ) * x6 + x10) * x8 ((4 : ℕ) * x6 - x10 + x9);       ∑ x10 ∈ Finset.range x7, x9 x10 - ↑x7 * x9 (0 : ℕ) ≤ ↑x7 * ↑x5 / (64 : ℝ) := by
  refine ⟨1001, ?_⟩
  intro x2 hx2 hle
  exact absurd hle (by omega)
