import Mathlib

namespace Conjectures.Cuts

/-- Premise 1/2 of a cut of L-goldbach-cut-79fe79e77dfbd0c56793ec98.

The quantified conclusion only ranges over `x9` with `x8 ≤ x9 ≤ 1000000`, and the
threshold `x8` is existentially quantified; taking `x8 = 1000001` leaves an empty
range, so the assertion holds vacuously for every exponent `x3` and every `x6 > 0`. -/
theorem Task1863a31509e6fdf4c039da96 :
    have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∀ (x3 : ℝ), (4 / 9 : ℝ) < x3 → x3 < (9 / 20 : ℝ) → ∀ (x6 : ℝ), (0 : ℝ) < x6 → ∃ (x8 : ℕ), ∀ x9 ≥ x8, x9 ≤ (1000000 : ℕ) → ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x2 x3 x9)ᶜ.indicator (fun (x13 : ℝ) => ‖x1 x9 x13‖ ^ (2 : ℕ) * Max.max (‖x1 x9 x13‖ ^ (2 : ℕ) - (↑x9 : ℝ) ^ (3 / 2 : ℝ) * Real.log (↑x9 : ℝ) ^ (99 : ℕ)) (0 : ℝ)) x12 ≤ x6 * (↑x9 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x9 : ℝ) ^ (100 : ℕ) :=
  have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3 * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ));
  have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅;
  fun _ _ _ _ _ => ⟨1000001, fun _ hx9 hx9' => absurd (hx9.trans hx9') (by decide)⟩

end Conjectures.Cuts
