import Mathlib

/-! Cut of `L-goldbach-cut-de91ed182d22bbc7baa19e0a` into initial segment (n <= 10^12) and tail (n > 10^12). -/

theorem Conjectures.Cuts.Cutca8ac0f577cd1b5b219572c7
    (h1 : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.Icc (2 : ℕ) x2 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x2}; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => Min.min x3.sqrt (x1 x4); ∃ (x4 : ℕ), ∀ x5 ≥ x4, x5 ≤ (10 : ℕ) ^ (12 : ℕ) → Even x5 → (4 : ℕ) * ∑ x8 ∈ x2 x5, (x3 x5 (x5 - (2 : ℕ) ^ x8) - x3 x5 (x5 + (2 : ℕ) - (2 : ℕ) ^ x8)) ≤ x5.sqrt * (x2 x5).card)
    (h2 : have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.Icc (2 : ℕ) x2 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x2}; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => Min.min x3.sqrt (x1 x4); ∃ (x4 : ℕ), ∀ x5 ≥ x4, (10 : ℕ) ^ (12 : ℕ) < x5 → Even x5 → (4 : ℕ) * ∑ x8 ∈ x2 x5, (x3 x5 (x5 - (2 : ℕ) ^ x8) - x3 x5 (x5 + (2 : ℕ) - (2 : ℕ) ^ x8)) ≤ x5.sqrt * (x2 x5).card) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.Icc (2 : ℕ) x2 | ((2 : ℕ) ^ x3) ^ (2 : ℕ) ≤ x2}; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => Min.min x3.sqrt (x1 x4); ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → (4 : ℕ) * ∑ x8 ∈ x2 x5, (x3 x5 (x5 - (2 : ℕ) ^ x8) - x3 x5 (x5 + (2 : ℕ) - (2 : ℕ) ^ x8)) ≤ x5.sqrt * (x2 x5).card) := by
  dsimp only [] at h1 h2 ⊢

  obtain ⟨N1, H1⟩ := h1 
  obtain ⟨N2, H2⟩ := h2 
  refine ⟨max N1 N2, ?_⟩
  intro n hn
  by_cases h : n ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact H1 n (le_trans (le_max_left _ _) hn) h
  · exact H2 n (le_trans (le_max_right _ _) hn) (lt_of_not_ge h)
