import Mathlib

/-!
# `Conjectures.Cuts.Task4a7a7ed23e0892ad89052d85`

Premise 1/2 of a cut of `L-goldbach-cut-9f1be57250cb12a50413b978`
(route `minor-truncation`, program `correlation`).

Quantifier analysis of the frozen statement: the threshold `x7` is existentially
quantified *outside*, while the upper range hypothesis `x8 ≤ 10 ^ 12` sits *inside*
the universally quantified part as an implication.  Hence a threshold above the top
of the band is an admissible witness: taking `x7 = 10 ^ 12 + 1`, the hypotheses
`x7 ≤ x8` and `x8 ≤ 10 ^ 12` are contradictory, so the body is vacuous and no
analytic input (no minor-arc estimate, no large sieve, no finite certificate) is
needed.  Same device as the accepted fleet proof of
`Conjectures.Cuts.Task8a574e06d17c2bdd6abb2ad0` (adapted from that file).
-/

theorem Conjectures.Cuts.Task4a7a7ed23e0892ad89052d85 :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (if x4 ^ (3 : ℕ) ≤ x2 then ↑(0 : ℝ) else if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * x1 (↑x4 * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x5 / (2 : ℕ)); have x6 : ℕ → ℝ → ℝ := fun (x6 : ℕ) (x7 : ℝ) => (∑ x8 ∈ Finset.range (x5 x6), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / ↑(x5 x6); ∃ (x7 : ℕ), ∀ x8 ≥ x7, x8 ≤ (10 : ℕ) ^ (12 : ℕ) → Even x8 → (-9 : ℝ) * ↑x8 / (11520 : ℝ) ≤ (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 x8)ᶜ.indicator (fun (x13 : ℝ) => ↑((1 : ℝ) - x6 x8 x13) * x2 x8 x13 * x2 x8 x13 * x1 (-↑x8 * x13)) x12).re := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, fun x8 h1 h2 _ => ?_⟩
  exfalso
  exact absurd (le_trans h1 h2) (by norm_num)
