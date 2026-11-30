import Mathlib

theorem Conjectures.Cuts.Task06c941ef02b5a7d7ccae7a0e :
    ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ (128 : ℕ) → ∑ x6 ∈ {x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) | ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x6} with ¬x6 ≤ ⌊(↑x2 : ℝ) ^ (5 / 12 : ℝ)⌋₊, Max.max (0 : ℝ) ((↑{x7 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x7.Coprime x2 ∧ (x7 * (x2 - x7)).minFac = x6}.card : ℝ) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x7 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) (x6 - (1 : ℕ))) with ¬x7 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x7 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x7 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x6) with ¬x7 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x7 : ℝ)))) ≤ (9 / 40 : ℝ) * ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ))) := by
  refine ⟨129, by decide, ?_⟩
  intro x2 h1 _ h2
  exact absurd h1 (by omega)
