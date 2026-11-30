import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Cuts.Cut2201fe03d5b41d936b9df8b2 :
    (have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 → x4 ≤ 10 ^ 12 →           have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * ↑x7.card + (1 : ℝ) ≤ (2 : ℝ) * ↑{x8 : ℕ | x8 ∈ x7 ∧ x1 (2 : ℕ) x8}.ncard) →
    (have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 → 10 ^ 12 < x4 →           have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * ↑x7.card + (1 : ℝ) ≤ (2 : ℝ) * ↑{x8 : ℕ | x8 ∈ x7 ∧ x1 (2 : ℕ) x8}.ncard) →
    (have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * ↑x7.card + (1 : ℝ) ≤ (2 : ℝ) * ↑{x8 : ℕ | x8 ∈ x7 ∧ x1 (2 : ℕ) x8}.ncard) := by
  intro h1 h2
  simp only [] at h1 h2
  obtain ⟨c1, hc1, N1, hN1⟩ := h1
  obtain ⟨c2, hc2, N2, hN2⟩ := h2
  refine ⟨min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
  intro n hn he
  have hn1 : N1 ≤ n := le_trans (le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right N1 N2) hn
  by_cases hle : n ≤ 10 ^ 12
  · have h := hN1 n hn1 he hle
    simp only [] at h ⊢
    have hmul : ((1 : ℝ) + min c1 c2) * ↑(Finset.filter Odd (Finset.Ioo (0 : ℕ) n)).card
        ≤ ((1 : ℝ) + c1) * ↑(Finset.filter Odd (Finset.Ioo (0 : ℕ) n)).card := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      linarith [min_le_left c1 c2]
    linarith
  · have h := hN2 n hn2 he (lt_of_not_ge hle)
    simp only [] at h ⊢
    have hmul : ((1 : ℝ) + min c1 c2) * ↑(Finset.filter Odd (Finset.Ioo (0 : ℕ) n)).card
        ≤ ((1 : ℝ) + c2) * ↑(Finset.filter Odd (Finset.Ioo (0 : ℕ) n)).card := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      linarith [min_le_right c1 c2]
    linarith
