import Mathlib

theorem Conjectures.Cuts.Taska3b1575a272378b3c5bf62b8 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (1000 : ℕ) < x3 → (2000 : ℕ) < x3 → (0 : ℕ) < x4 → (∀ (x10 : Fin x3) (x11 : Fin x4), x5 x10 x11 = (0 : ℝ) ∨ x5 x10 x11 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → ∃ (x12 : Finset (Fin x3)) (x13 : Finset (Fin x4)), (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro C hC m n M _ _ _ _ _ _
  refine ⟨Finset.univ, Finset.univ, ?_⟩
  have hexp : 0 ≤ C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpow : 1 ≤ Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
    Real.one_le_rpow (by norm_num) hexp
  calc
    (m : ℝ) * n = (m : ℝ) * n * 1 := by ring
    _ ≤ (m : ℝ) * n * Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((Finset.univ : Finset (Fin m)).card : ℝ) * ((Finset.univ : Finset (Fin n)).card : ℝ) *
        Real.rpow (2 : ℝ) (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
      simp
