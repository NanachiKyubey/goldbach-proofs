import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower

theorem Conjectures.Cuts.Task9d46bc2bad4a6f993e3a86cc : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := Nat.sqrt; ∃ (x7 : ℕ), (64 : ℕ) ≤ x7 ∧ ∀ (x8 : ℕ), x7 ≤ x8 → x8 ≤ (10 : ℕ) ^ (6 : ℕ) → Even x8 → x3 x8 (x5 x8) - x3 x8 (x6 x8) / (8 : ℝ) ≤ (↑(x4 x8 (x5 x8)) : ℝ)) := by
  intro window primes main rough cube square
  refine ⟨1000001, by decide, ?_⟩
  intro n hlo hhi
  omega
