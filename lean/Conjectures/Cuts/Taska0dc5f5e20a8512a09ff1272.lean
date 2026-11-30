import Mathlib

theorem Conjectures.Cuts.Taska0dc5f5e20a8512a09ff1272 : (∀ (x1 : ℕ), (0 : ℕ) < {x2 ∈ Finset.range ((2 : ℕ) * x1 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x2 ∧ Nat.Prime ((2 : ℕ) * x1 ^ (6 : ℕ) - x2)}.card → ∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ x3 + x4 = (2 : ℕ) * x1 ^ (6 : ℕ) ∧ x3 ≤ x4) := by
  intro n hpos
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at hp_mem
  obtain ⟨hp_lt, hp_prime, hq_prime⟩ := hp_mem
  have hp_le : p ≤ 2 * n ^ 6 := by omega
  by_cases hle : p ≤ 2 * n ^ 6 - p
  · exact ⟨p, 2 * n ^ 6 - p, hp_prime, hq_prime, by omega, hle⟩
  · have hlt : 2 * n ^ 6 - p < p := Nat.lt_of_not_le hle
    exact ⟨2 * n ^ 6 - p, p, hq_prime, hp_prime, by omega, le_of_lt hlt⟩
