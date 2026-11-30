import Mathlib

theorem Conjectures.Cuts.Taskadc910ee9bca883540ae9b04 : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | x1 ≤ (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 ≤ (2 : ℕ) * x1}; have x2 : ℕ → ℕ → Finset ℕ := fun (x2 x3 : ℕ) => {x4 ∈ x1 x2 | x4 % (6 : ℕ) = x3}; ∀ (x3 x4 : ℕ), (720 : ℕ) ≤ x3 → x4 < (6 : ℕ) → x3 ≤ (20 : ℕ) * (x2 x3 x4).card) := by
  intro A B N r hN hr
  have hB : B N r = ((Finset.range (N + 1)).filter (fun m => N ≤ 3 * m ∧ 3 * m ≤ 2 * N)).filter (fun m => m % 6 = r) := rfl
  have hmem : ∀ k ∈ Finset.range ((N + 19) / 20), 6 * ((N + 2) / 3 / 6 + 1) + r + 6 * k ∈ B N r := by
    intro k hk
    rw [hB]
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨⟨by omega, by omega, by omega⟩, by omega⟩
  have himg : ((Finset.range ((N + 19) / 20)).image
      (fun k => 6 * ((N + 2) / 3 / 6 + 1) + r + 6 * k)).card = (N + 19) / 20 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k1 _ k2 _ h
      simp only at h
      omega
  have hsub : (Finset.range ((N + 19) / 20)).image
      (fun k => 6 * ((N + 2) / 3 / 6 + 1) + r + 6 * k) ⊆ B N r := by
    intro m hm
    simp only [Finset.mem_image] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    exact hmem k hk
  have hle : (N + 19) / 20 ≤ (B N r).card := by
    rw [← himg]
    exact Finset.card_le_card hsub
  omega
