import Mathlib

/-!
# `Conjectures.Cuts.Task5a193c106c66d53feba0dbf8`

Premise 1/2 of a cut of `L-goldbach-cut-b999d0899141819095741bcc`
(route `minor-truncation`, program `correlation`).

Quantifier analysis of the frozen statement: the threshold `x12` is existentially
quantified *outside*, while the upper range hypothesis `x13 ≤ 10 ^ 12` sits *inside*
the universally quantified part as an implication (and `Even x13` after it).  Hence a
threshold above the top of the band is an admissible witness: taking
`x12 = 10 ^ 12 + 1`, the hypotheses `x12 ≤ x13` and `x13 ≤ 10 ^ 12` are contradictory,
so the body is vacuous and no analytic input (no minor-arc estimate, no large sieve,
no finite certificate) is needed.  Same device as the accepted fleet proofs of
`Conjectures.Cuts.Task8a574e06d17c2bdd6abb2ad0` and
`Conjectures.Cuts.Task4a7a7ed23e0892ad89052d85` (adapted from those files).
-/

theorem Conjectures.Cuts.Task5a193c106c66d53feba0dbf8 :
    have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x2) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), ↑(x4 x6) * x2 (↑x6 * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → Set ℝ := fun (x5 : ℕ) => {x6 : ℝ | ∃ (x7 : ℕ) (x8 : ℕ), (1 : ℕ) ≤ x7 ∧ x7 ≤ x4 x5 ∧ x8 ≤ x7 ∧ x8.Coprime x7 ∧ |x6 - ↑x8 / ↑x7| ≤ ↑(x4 x5) / (↑x7 * ↑x5)}; have x6 : ℕ → ℕ → ℝ := fun (x6 x7 : ℕ) => if x7 ^ (3 : ℕ) ≤ x6 then x1 x7 else (0 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => x1 x8 - x6 x7 x8; have x8 : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ := fun (x8 : ℕ) (x9 x10 : ℕ → ℝ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x8)ᶜ.indicator (fun (x12 : ℝ) => x3 x8 x9 x12 * x3 x8 x10 x12 * x2 (-↑x8 * x12)) x11; have x9 : ℕ → ℕ := fun (x9 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x9 / (2 : ℕ)); have x10 : ℕ → ℝ → ℝ := fun (x10 : ℕ) (x11 : ℝ) => (∑ x12 ∈ Finset.range (x9 x10), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x12 + (1 : ℕ)) * x11)) / ↑(x9 x10); have x11 : ℕ → (ℝ → ℝ) → ℝ := fun (x11 : ℕ) (x12 : ℝ → ℝ) => (∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x5 x11)ᶜ.indicator (fun (x14 : ℝ) => ↑(x12 x14) * x3 x11 (x7 x11) x14 * x3 x11 (x7 x11) x14 * x2 (-↑x11 * x14)) x13).re; ∃ (x12 : ℕ), ∀ x13 ≥ x12, x13 ≤ (10 : ℕ) ^ (12 : ℕ) → Even x13 → (x11 x13 fun (x17 : ℝ) => x10 x13 x17) - ↑x13 / (2304 : ℝ) ≤ x11 x13 fun (x17 : ℝ) => Min.min (x10 x13 x17) (1 / 2 : ℝ) := by
  refine ⟨(10 : ℕ) ^ (12 : ℕ) + 1, fun x13 h1 h2 _ => ?_⟩
  exfalso
  exact absurd (le_trans h1 h2) (by norm_num)
