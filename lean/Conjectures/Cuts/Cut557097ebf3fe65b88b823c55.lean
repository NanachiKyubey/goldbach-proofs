import Mathlib
import Conjectures.Goldbach.FareyInitialSieveLower

-- child 1 zh: 有界情形：x2 至多 10^7
-- child 1 en: bounded case: x2 is at most 10^7
-- child 2 zh: 尾部情形：x2 超过 10^7
-- child 2 en: tail case: x2 exceeds 10^7

theorem Conjectures.Cuts.Cut557097ebf3fe65b88b823c55
    (h₁ : ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (10000000 : ℕ) → Even x2 → (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ) - (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ) ≤ (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) + ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) / (16 : ℝ))
    (h₂ : ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → (10000000 : ℕ) < x2 → Even x2 → (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ) - (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ) ≤ (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) + ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) / (16 : ℝ))
    : (∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ) - (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ) ≤ (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) + ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) / (16 : ℝ)) := by
  rcases h₁ with ⟨a, ha64, ha⟩
  rcases h₂ with ⟨b, hb64, hb⟩
  refine ⟨max a b, le_trans ha64 (le_max_left a b), ?_⟩
  intro x2 hx2 hEven
  by_cases h : x2 ≤ (10000000 : ℕ)
  · exact ha x2 (le_trans (le_max_left a b) hx2) h hEven
  · have hgt : (10000000 : ℕ) < x2 := Nat.lt_of_not_ge h
    exact hb x2 (le_trans (le_max_right a b) hx2) hgt hEven
