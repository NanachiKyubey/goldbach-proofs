import Mathlib

theorem not_task :
    ¬ (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), Nat.Prime x2 → ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x2 ∧ x5.2 < x2) ∧ ((2 : ℝ) + x1) * (↑x2 : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | (x5.1.1.1 < x5.1.2.1 ∨ x5.1.1.1 = x5.1.2.1 ∧ x5.1.1.2 < x5.1.2.2) ∧ (x5.1.2.1 < x5.2.1 ∨ x5.1.2.1 = x5.2.1 ∧ x5.1.2.2 < x5.2.2) ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)) := by
  rintro ⟨x1, hx1, h⟩
  obtain ⟨x4, hmem, hcard⟩ := h 2 Nat.prime_two
  have hsub : x4 ⊆ (Finset.range 2) ×ˢ (Finset.range 2) := by
    intro z hz
    have hz' := hmem z hz
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨hz'.1, hz'.2⟩
  have hcard4 : x4.card ≤ 4 := by
    calc x4.card ≤ ((Finset.range 2) ×ˢ (Finset.range 2)).card := Finset.card_le_card hsub
      _ = 4 := by simp
  have hnn : (0 : ℝ) ≤ (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | (x5.1.1.1 < x5.1.2.1 ∨ x5.1.1.1 = x5.1.2.1 ∧ x5.1.1.2 < x5.1.2.2) ∧ (x5.1.2.1 < x5.2.1 ∨ x5.1.2.1 = x5.2.1 ∧ x5.1.2.2 < x5.2.2) ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) :=
    Nat.cast_nonneg _
  push_cast at hcard
  have hexp : ((2 : ℝ) + x1) * 2 = 4 + 2 * x1 := by ring
  have hle : (4 : ℝ) + 2 * x1 ≤ (↑x4.card : ℝ) := by linarith
  have hcast : (↑x4.card : ℝ) ≤ 4 := by exact_mod_cast hcard4
  linarith

theorem Conjectures.Cuts.Refuteff83a8353269cb72fe415775 : ¬ (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), Nat.Prime x2 → ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x2 ∧ x5.2 < x2) ∧ ((2 : ℝ) + x1) * (↑x2 : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | (x5.1.1.1 < x5.1.2.1 ∨ x5.1.1.1 = x5.1.2.1 ∧ x5.1.1.2 < x5.1.2.2) ∧ (x5.1.2.1 < x5.2.1 ∨ x5.1.2.1 = x5.2.1 ∧ x5.1.2.2 < x5.2.2) ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)) := by
  first
  | exact not_task
