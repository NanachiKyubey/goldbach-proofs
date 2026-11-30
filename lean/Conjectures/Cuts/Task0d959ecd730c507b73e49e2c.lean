import Mathlib

theorem Conjectures.Cuts.Task0d959ecd730c507b73e49e2c : (∀ (x1 : ℕ) (x2 : Finset (Fin x1 × Fin (4 : ℕ))) (x3 : Fin x1 × Fin (4 : ℕ) → ℕ), Function.Injective x3 → (∀ x5 ∈ x2, {x7 ∈ x2 | x3 x5 < x3 x7}.card ≤ (1 : ℕ)) → x2.card ≤ (2 : ℕ)) := by
  classical
  intro n S rank hinj htail
  rcases S.eq_empty_or_nonempty with hempty | hnonempty
  · simp [hempty]
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image rank hnonempty
  have hsub : S.erase a ⊆ S.filter (fun b => rank a < rank b) := by
    intro b hb
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
    exact Finset.mem_filter.mpr ⟨hmem, lt_of_le_of_ne (hmin b hmem)
      (fun h => hne (hinj h.symm))⟩
  have hrest := (Finset.card_le_card hsub).trans (htail a ha)
  have hcard := Finset.card_erase_add_one ha
  omega
