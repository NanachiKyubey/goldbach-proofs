import Mathlib

theorem Conjectures.Cuts.Task22489c11f90be4f17d379382 : (∀ (x1 : ℕ → Bool) (x2 : ℕ), (1 : ℕ) ≤ x2 → ((∃ (x4 : ℕ) (x5 : ℕ), x1 x4 = Bool.true ∧ x1 x5 = Bool.true ∧ x4 + x5 + (1 : ℕ) = x2) ↔ (0 : ℕ) < {x4 ∈ Finset.range ((x2 - (1 : ℕ)) / (2 : ℕ) + (1 : ℕ)) | x1 x4 = Bool.true ∧ x1 (x2 - (1 : ℕ) - x4) = Bool.true}.card)) := by
  intro f n hn
  rw [Finset.card_pos]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    by_cases h : a ≤ b
    · refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha, ?_⟩⟩
      rwa [show n - 1 - a = b by omega]
    · refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb, ?_⟩⟩
      rwa [show n - 1 - b = a by omega]
  · rintro ⟨a, ha⟩
    obtain ⟨hr, hf, hg⟩ := Finset.mem_filter.mp ha
    have h := Finset.mem_range.mp hr
    exact ⟨a, n - 1 - a, hf, hg, by omega⟩
