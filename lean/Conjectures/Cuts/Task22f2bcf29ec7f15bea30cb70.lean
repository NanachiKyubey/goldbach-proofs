import Mathlib

namespace Conjectures.Cuts.Task22f2bcf29ec7f15bea30cb70_aux

end Conjectures.Cuts.Task22f2bcf29ec7f15bea30cb70_aux

theorem Conjectures.Cuts.Task22f2bcf29ec7f15bea30cb70 :
    have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (if x4 ^ (3 : ℕ) ≤ x2 then ↑(0 : ℝ) else if Nat.Prime x4 then ↑(Real.log ↑x4) else (0 : ℂ)) * x1 (↑x4 * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℕ := fun (x5 : ℕ) => Max.max (1 : ℕ) (Nat.log (2 : ℕ) x5 / (2 : ℕ)); have x6 : ℕ → ℝ → ℝ := fun (x6 : ℕ) (x7 : ℝ) => (∑ x8 ∈ Finset.range (x5 x6), Real.cos ((2 : ℝ) * Real.pi * (2 : ℝ) ^ (x8 + (1 : ℕ)) * x7)) / ↑(x5 x6); ∃ (x7 : ℕ), ∀ x8 ≥ x7, Even x8 → x8 ≤ (10 : ℕ) ^ (19 : ℕ) → (-9 : ℝ) * ↑x8 / (11520 : ℝ) ≤ (∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x4 x8)ᶜ.indicator (fun (x13 : ℝ) => ↑((1 : ℝ) - x6 x8 x13) * x2 x8 x13 * x2 x8 x13 * x1 (-↑x8 * x13)) x12).re := by
  refine ⟨(10 : ℕ) ^ (19 : ℕ) + 1, ?_⟩
  intro x8 h1 _ h3
  exact absurd h3 (by omega)

