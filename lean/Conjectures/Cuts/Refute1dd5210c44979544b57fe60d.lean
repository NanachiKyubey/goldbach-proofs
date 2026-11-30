import Mathlib

theorem Conjectures.Cuts.Refute1dd5210c44979544b57fe60d : ¬ (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → (∃ x6 ∈ x3, x1 / (2 : ℕ) ≤ x6) → ∀ (x7 : ℕ), (1 : ℝ) + ↑{x8 ∈ Finset.range (x1 ^ x7) | (∀ x9 < x7, x8 / x1 ^ x9 % x1 ∈ x3) ∧ ∀ x9 < x7, x9 + (1 : ℕ) < x7 → x8 / x1 ^ x9 % x1 ≠ x8 / x1 ^ (x9 + (1 : ℕ)) % x1}.card ≤ (2 : ℝ) * ↑x3.card * ((1 : ℝ) + ↑{x8 ∈ Finset.Ico (x1 ^ x7 / (2 : ℕ)) (x1 ^ x7) | (∀ x9 < x7, x8 / x1 ^ x9 % x1 ∈ x3) ∧ ∀ x9 < x7, x9 + (1 : ℕ) < x7 → x8 / x1 ^ x9 % x1 ≠ x8 / x1 ^ (x9 + (1 : ℕ)) % x1}.card)) := by
  intro h
  have hsub : ({0,1,2} : Finset ℕ) ⊆ Finset.range 5 := by decide
  have hcard : 2 ≤ ({0,1,2} : Finset ℕ).card := by decide
  have hmem : (2 : ℕ) ∈ ({0,1,2} : Finset ℕ) := by decide
  have hh := h 5 (by norm_num) ({0,1,2} : Finset ℕ) hsub hcard ⟨2, hmem, by decide⟩ 2
  have hSf : ({x8 ∈ Finset.range ((5 : ℕ) ^ (2 : ℕ)) | (∀ x9 < (2 : ℕ), x8 / (5 : ℕ) ^ x9 % (5 : ℕ) ∈ ({0,1,2} : Finset ℕ)) ∧ ∀ x9 < (2 : ℕ), x9 + (1 : ℕ) < (2 : ℕ) → x8 / (5 : ℕ) ^ x9 % (5 : ℕ) ≠ x8 / (5 : ℕ) ^ (x9 + (1 : ℕ)) % (5 : ℕ)}).card = 6 := by decide
  have hSh : ({x8 ∈ Finset.Ico ((5 : ℕ) ^ (2 : ℕ) / (2 : ℕ)) ((5 : ℕ) ^ (2 : ℕ)) | (∀ x9 < (2 : ℕ), x8 / (5 : ℕ) ^ x9 % (5 : ℕ) ∈ ({0,1,2} : Finset ℕ)) ∧ ∀ x9 < (2 : ℕ), x9 + (1 : ℕ) < (2 : ℕ) → x8 / (5 : ℕ) ^ x9 % (5 : ℕ) ≠ x8 / (5 : ℕ) ^ (x9 + (1 : ℕ)) % (5 : ℕ)}).card = 0 := by decide
  have hD : (({0,1,2} : Finset ℕ).card : ℝ) = 3 := by
    have : ({0,1,2} : Finset ℕ).card = 3 := by decide
    exact_mod_cast this
  rw [hSf, hSh, hD] at hh
  norm_num at hh
