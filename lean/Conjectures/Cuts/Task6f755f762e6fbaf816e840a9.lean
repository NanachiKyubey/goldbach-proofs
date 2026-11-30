import Mathlib

theorem Conjectures.Cuts.Task6f755f762e6fbaf816e840a9 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 x5 : ℕ), (1000 : ℕ) ≤ x3 → (0 : ℕ) < x4 → (0 : ℕ) < x5 → x4 ≤ (2 : ℕ) ^ x3 → x5 ≤ (2 : ℕ) ^ x3 → ∀ (x11 : Matrix (Fin x4) (Fin x5) ℝ), (∀ (x12 : Fin x4) (x13 : Fin x5), x11 x12 x13 = (0 : ℝ) ∨ x11 x12 x13 = (1 : ℝ)) → x11.rank ≤ x3 + (1 : ℕ) → (2 : ℝ) * ∑ x14 : Fin x4, ∑ x15 : Fin x5, x11 x14 x15 ≤ (↑x4 : ℝ) * (↑x5 : ℝ) → ∃ (x15 : Finset (Fin x4)) (x16 : Finset (Fin x5)), (↑x4 : ℝ) * (↑x5 : ℝ) ≤ (↑x15.card : ℝ) * (↑x16.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x3 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro x1 hx1 x3 x4 x5 _ _ _ _ _ x11 _ _ _
  refine ⟨Finset.univ, Finset.univ, ?_⟩
  simp only [Finset.card_univ, Fintype.card_fin]
  have hexp : 0 ≤ x1 * (↑x3 : ℝ).rpow (49999 / 100000 : ℝ) :=
    mul_nonneg hx1.le (Real.rpow_nonneg (Nat.cast_nonneg x3) _)
  have hpow : (1 : ℝ) ≤ Real.rpow (2 : ℝ) (x1 * (↑x3 : ℝ).rpow (49999 / 100000 : ℝ)) :=
    Real.one_le_rpow (by norm_num) hexp
  exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg x4) (Nat.cast_nonneg x5)) hpow
