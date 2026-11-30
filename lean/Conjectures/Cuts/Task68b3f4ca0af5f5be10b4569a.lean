import Mathlib

namespace Conjectures.Cuts.Task68b3f4ca0af5f5be10b4569a_aux

theorem small_range_vacuous :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, x3 ≤ (1000000 : ℕ) → False := by
  refine ⟨1, by norm_num, 1000001, fun x3 h1 h2 => absurd h1 (by omega)⟩

end Conjectures.Cuts.Task68b3f4ca0af5f5be10b4569a_aux

theorem Conjectures.Cuts.Task68b3f4ca0af5f5be10b4569a :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, x3 ≤ (1000000 : ℕ) → ∃ (x6 : Finset ℕ), ↑x6.card ≤ x1 * ↑x3 ^ (4 / 7 : ℝ) ∧ ∀ x7 ∈ {x8 ∈ Finset.Icc x3 ((2 : ℕ) * x3) | Even x8 ∧ (2 : ℕ) * x8 ≤ (3 : ℕ) * x3}, x7 ∉ x6 → ∃ (x10 : ℕ → ℕ → ℝ), (∀ (x11 x12 : ℕ), (1 / 2 : ℝ) ≤ x10 x11 x12 ∧ x10 x11 x12 ≤ (2 : ℝ)) ∧ -(3 / 4 : ℝ) * ↑x7 ≤ (∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), {x12 : ℝ | ∃ (x13 : ℕ) (x14 : ℕ), (1 : ℕ) ≤ x13 ∧ x13 ≤ Nat.log (2 : ℕ) (x7 + (2 : ℕ)) ^ (2 : ℕ) ∧ x14 ≤ x13 ∧ x14.Coprime x13 ∧ |x12 - ↑x14 / ↑x13| ≤ x10 x13 x14 * ↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ)) ^ (2 : ℕ)) / (↑x13 * ↑x7)}ᶜ.indicator (fun (x12 : ℝ) => (∑ x13 ∈ Finset.range (x7 + (1 : ℕ)), ↑(if Nat.Prime x13 then Real.log ↑x13 else (0 : ℝ)) * Complex.exp (↑((2 : ℝ) * Real.pi * (↑x13 * x12)) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x7 * x12)) * Complex.I)) x11).re := by
  refine ⟨1, by norm_num, 1000001, fun x3 h1 h2 => absurd h1 (by omega)⟩
