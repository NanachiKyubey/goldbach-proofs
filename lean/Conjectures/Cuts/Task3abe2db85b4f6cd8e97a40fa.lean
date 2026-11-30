import Mathlib
import Conjectures.Goldbach.FareyInitialSieveUpper

theorem Conjectures.Cuts.Task3abe2db85b4f6cd8e97a40fa :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => ⌊(↑x4 : ℝ) ^ ((1 : ℝ) / (↑x5 : ℝ))⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := Nat.sqrt; have x7 : ℕ → ℕ → ℕ := fun (x7 x8 : ℕ) => {x9 ∈ x1 x7 | x9.Coprime x7 ∧ x8 < (x9 * (x7 - x9)).minFac}.card; ∃ (x8 : ℕ), (8 : ℕ) ≤ x8 ∧ ∀ (x9 : ℕ), x8 ≤ x9 → ∃ (x11 : ℕ), (64 : ℕ) ≤ x11 ∧ ∀ (x12 : ℕ), x11 ≤ x12 → Even x12 → (↑(x7 x12 (x4 x12 x9)) : ℝ) ≤ x3 x12 (x4 x12 x9) + x3 x12 (x6 x12) / (8 : ℝ) := by
  exact Conjectures.Goldbach.FareyInitialSieveUpper
