import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Task9516bad920f2dda8d8fde257`

Bounded base segment of the minor-truncation route: some constant `x1 > 0` and threshold `x2`
keep the exceptional-set bound `card ≤ x1 * x3 ^ (4/7)` and the prime-representation conclusion
for every `x3` with `x2 ≤ x3 ≤ 4096`.

The quantified statement reads `∃ x1, 0 < x1 ∧ ∃ x2, ∀ x3 ≥ x2, x3 ≤ 4096 → …`, so the
threshold is existentially chosen *before* the range is fixed.  The largest admissible segment is
empty: taking `x2 = 4097` leaves no `x3` with `x2 ≤ x3 ≤ 4096`, and the implication is
vacuously true for every `x1 > 0`.  Hence the exceptional set, the width function `x10` and the
integral are never needed.

Self-contained: Mathlib only.  Adapted from the sibling cut proofs of this route
(`Conjectures.Cuts.Task36dcd6afae6c39b7149e6c51` and `Conjectures.Cuts.Task35ddf64841fa73709ee305aa`),
which likewise reduce their statement to its hypothesis on the range.
-/

theorem Conjectures.Cuts.Task9516bad920f2dda8d8fde257 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, x3 ≤ (4096 : ℕ) → ∃ (x6 : Finset ℕ), ↑x6.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x7 ∈ {x8 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x8 ∧ ¬(2 : ℕ) * x8 ≤ (3 : ℕ) * x3}, x7 ∉ x6 → ∃ (x10 : ℕ → ℕ → ℝ), (∀ (x11 x12 : ℕ), (1 / 2 : ℝ) ≤ x10 x11 x12 ∧ x10 x11 x12 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x7 ≤ (∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ Nat.log (2 : ℕ) (x7 + (2 : ℕ)) ^ (2 : ℕ) ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ x10 x13 x14 * ↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x13 * ↑x7)}ᶜ.indicator (fun (x12 : ℝ) => (∑ x13 ∈ Finset.range (x7 + (1 : ℕ)), ↑(if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x13 * x12)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x7 * x12)) * Complex.I)) x11).re := by
  refine ⟨1, by norm_num, 4097, ?_⟩
  intro x3 hx3 hx4
  omega
