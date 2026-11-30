import Mathlib

/-!
# `Conjectures.Cuts.Taskbda4c9002e3953e1faf5e9fc`

Premise of a cut of the route `minor-truncation` (program `correlation`).

The statement is `∃ x9 : ℕ, ∀ x10 ≥ x9, x10 ≤ 10 ^ 12 → Even x10 → …`, so the threshold is
chosen existentially *before* the bounded range `x10 ≤ 10 ^ 12` is fixed.  Taking
`x9 = 10 ^ 12 + 1` leaves no `x10` with `x9 ≤ x10 ≤ 10 ^ 12`, and the implication is vacuously
true.  None of the analytic content (the von Mangoldt-type weight `x1`, the additive character
`x2`, the exponential sum `x3`, the Farey major-arc set `x5`, the truncation `x6`, the residual
weight `x7`, the minor-arc correlation integral `x8`, or the budget `n / 288`) is ever needed.

Self-contained: Mathlib only.  Same reduction-by-vacuity as the sibling cut proofs
`Conjectures.Cuts.Task19f13556602d88c674bec49e` and `Conjectures.Cuts.Taska5b447bfe861e25399a191e7`.
-/

theorem Conjectures.Cuts.Taskbda4c9002e3953e1faf5e9fc :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x8 : ℕ) (x9 x10 : ℕ → ℝ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x12 : ℝ) => x3 x8 x9 x12 * x3 x8 x10 x12 * x2 (-↑x8 * x12)) x11; ∃ (x9 : ℕ), ∀ x10 ≥ x9, x10 ≤ (10 : ℕ) ^ (12 : ℕ) → Even x10 → -↑x10 / (288 : ℝ) ≤ (x8 x10 (x7 x10) (x7 x10)).re := by
  intro x1 x2 x3 x4 x5 x6 x7 x8
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x10 h1 h2
  omega
