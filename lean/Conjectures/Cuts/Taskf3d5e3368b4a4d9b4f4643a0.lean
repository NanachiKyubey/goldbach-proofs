import Conjectures.Goldbach.FareyInitialSieveLower

namespace Conjectures.Cuts

theorem Taskf3d5e3368b4a4d9b4f4643a0 :
    ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → (10000000 : ℕ) < x2 → (100000000 : ℕ) < x2 → x2 ≤ (1000000000 : ℕ) → Even x2 → (↑{x8 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x8.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x8 * (x2 - x8)).minFac}.card : ℝ) - (↑{x8 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x8.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x8 * (x2 - x8)).minFac}.card : ℝ) ≤ (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x8 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x8 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x8 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x8 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊) with ¬x8 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x8 : ℝ)) + ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x8 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x8 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x8 : ℝ))) / (16 : ℝ) := by
  refine ⟨1000000001, by norm_num, ?_⟩
  intro x2 hx1 _ _ hx2 _
  omega

end Conjectures.Cuts
