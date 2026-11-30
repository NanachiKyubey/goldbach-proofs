import Mathlib

theorem Conjectures.Cuts.Task4f500474d2e0a6b826ef24b4 :
    let x1 : ℕ → Prop := fun (x1 : ℕ) => {x2 ∈ x1.primeFactors | x2 % (4 : ℕ) = (3 : ℕ) ∧ ¬Even (padicValNat x2 x1)}.card = (0 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ if (3 : ℕ) ∣ x2 - (1 : ℕ) then (9 : ℕ) ∣ x2 - (1 : ℕ) ∧ x1 ((x2 - (1 : ℕ)) / (9 : ℕ)) else x1 (x2 - (1 : ℕ)); have x3 : ℕ → ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.range (x3 + (1 : ℕ)) | x2 x4 ∧ x2 (x3 - x4)}.card; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.Icc (2 : ℕ) x4 | Even x5 ∧ x5 % (9 : ℕ) ≠ (5 : ℕ) ∧ x5 % (9 : ℕ) ≠ (8 : ℕ)}; ∃ (x5 : ℕ), ∀ x6 ≥ x5, x6 ≤ (1000000 : ℕ) → ∑ x9 ∈ x4 x6, Max.max (0 : ℝ) (√↑x6 - ↑(x3 x9)) ^ (2 : ℕ) ≤ ↑x6 ^ ((1 : ℝ) - (1 / 2 : ℝ)) * ↑x6 := by
  refine ⟨1000001, ?_⟩
  intro x6 h1 h2
  omega
