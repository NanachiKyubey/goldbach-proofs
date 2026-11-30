import Mathlib

/-!
# `Conjectures.Cuts.Task696a317771887d6dbcbe5b3d`

Premise 1/2 of a cut of `L-goldbach-cut-333a86dc2c79f487e8a11f98`.

The statement is `∃ x12, ∀ x13 ≥ x12, x13 ≤ 10 ^ 12 → Even x13 → …`, so the threshold is
chosen existentially *before* the bounded range is fixed.  Taking `x12 = 10 ^ 12 + 1` leaves no
`x13` with `x12 ≤ x13 ≤ 10 ^ 12`, and the implication is vacuously true.  None of the auxiliary
definitions (the prime-log exponential sums, the Farey major-arc set, the minor-arc integral
`x8`) is ever needed.

Self-contained: Mathlib only.  Adapted from the sibling cut proof
`Conjectures.Cuts.Task9516bad920f2dda8d8fde257`, which reduces its statement to the hypothesis on
the range in exactly the same way.
-/

theorem Conjectures.Cuts.Task696a317771887d6dbcbe5b3d :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x8 : ℕ) (x9 x10 : ℕ → ℝ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x12 : ℝ) => x3 x8 x9 x12 * x3 x8 x10 x12 * x2 (-↑x8 * x12)) x11; have x9 : ℕ → ℕ := fun (x9 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x9 / (2 : ℕ)); have x10 : ℕ → ℝ → ℝ := fun (x10 : ℕ) (x11 : ℝ) => (∑ x12 ∈ Finset.range (x9 x10), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x12 + (1 : ℕ)) * x11)) / ↑(x9 x10); have x11 : ℕ → (ℝ → ℝ) → ℝ := fun (x11 : ℕ) (x12 : ℝ → ℝ) => (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x11)ᶜ.indicator (fun (x14 : ℝ) => ↑(x12 x14) * x3 x11 (x7 x11) x14 * x3 x11 (x7 x11) x14 * x2 (-↑x11 * x14)) x13).re; ∃ (x12 : ℕ), ∀ x13 ≥ x12, x13 ≤ (10 : ℕ) ^ (12 : ℕ) → Even x13 → -↑x13 / (1152 : ℝ) ≤ (x8 x13 (x7 x13) (x7 x13)).re := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x13 hx13 hx14
  omega
