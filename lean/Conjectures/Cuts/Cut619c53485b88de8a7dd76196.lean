import Mathlib

/-! Cut of `L-goldbach-cut-5b1080c4c1c0b1cdb728ea78` into an initial segment (n <= 10^12) and a tail (n > 10^12). -/

theorem Conjectures.Cuts.Cut619c53485b88de8a7dd76196
    (h1 : ∃ (x1 : ℕ), ∀ x2 ≥ x1, x2 ≤ (10 : ℕ) ^ (12 : ℕ) →     have x4 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ);     (2 : ℕ) * x4.sqrt * Nat.log (2 : ℕ) x4 < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | IsPrimePow x5 ∧ IsPrimePow (x4 - x5)}.card)
    (h2 : ∃ (x1 : ℕ), ∀ x2 ≥ x1, (10 : ℕ) ^ (12 : ℕ) < x2 →     have x4 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ);     (2 : ℕ) * x4.sqrt * Nat.log (2 : ℕ) x4 < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | IsPrimePow x5 ∧ IsPrimePow (x4 - x5)}.card) :
    (∃ (x1 : ℕ),   ∀ x2 ≥ x1,     have x4 : ℕ := (2 : ℕ) * x2 ^ (6 : ℕ);     (2 : ℕ) * x4.sqrt * Nat.log (2 : ℕ) x4 < {x5 ∈ Finset.range (x4 + (1 : ℕ)) | IsPrimePow x5 ∧ IsPrimePow (x4 - x5)}.card) := by
  dsimp only [] at h1 h2 ⊢
  obtain ⟨N1, H1⟩ := h1
  obtain ⟨N2, H2⟩ := h2
  refine ⟨max N1 N2, ?_⟩
  intro n hn
  by_cases h : n ≤ (10 : ℕ) ^ (12 : ℕ)
  · exact H1 n (le_trans (le_max_left _ _) hn) h
  · exact H2 n (le_trans (le_max_right _ _) hn) (lt_of_not_ge h)
