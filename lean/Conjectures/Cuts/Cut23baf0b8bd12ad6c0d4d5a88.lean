import Mathlib

/-! Cut of `L-goldbach-cut-3d3cc56932e2fad48139c9cc` into initial segment (n <= 10^12) and tail. -/

theorem Conjectures.Cuts.Cut23baf0b8bd12ad6c0d4d5a88
    (h1 : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | (2 : ℕ) ≤ x2 ∧ ((2 : ℕ) ^ x2) ^ (2 : ℕ) ≤ x1}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x3 ∧ Nat.Prime (x2 - x3)}.card; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 (x3 - (2 : ℕ) ^ x4) = (0 : ℕ)}; ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → x5 ≤ (10 : ℕ) ^ (12 : ℕ) → Even x5 → (2 : ℕ) * (x3 (x5 + (2 : ℕ))).card < (x1 x5).card)
    (h2 : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | (2 : ℕ) ≤ x2 ∧ ((2 : ℕ) ^ x2) ^ (2 : ℕ) ≤ x1}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x3 ∧ Nat.Prime (x2 - x3)}.card; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 (x3 - (2 : ℕ) ^ x4) = (0 : ℕ)}; ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → (10 : ℕ) ^ (12 : ℕ) < x5 → Even x5 → (2 : ℕ) * (x3 (x5 + (2 : ℕ))).card < (x1 x5).card) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | (2 : ℕ) ≤ x2 ∧ ((2 : ℕ) ^ x2) ^ (2 : ℕ) ≤ x1}; have x2 : ℕ → ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x3 ∧ Nat.Prime (x2 - x3)}.card; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 (x3 - (2 : ℕ) ^ x4) = (0 : ℕ)}; ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (2 : ℕ) * (x3 (x5 + (2 : ℕ))).card < (x1 x5).card) := by
  dsimp only [] at h1 h2 ⊢
  obtain ⟨N1, H1⟩ := h1
  obtain ⟨N2, H2⟩ := h2
  refine ⟨max N1 N2, ?_⟩
  intro n hn he
  by_cases h : n ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact H1 n (le_trans (le_max_left _ _) hn) h he
  · exact H2 n (le_trans (le_max_right _ _) hn) (lt_of_not_ge h) he
