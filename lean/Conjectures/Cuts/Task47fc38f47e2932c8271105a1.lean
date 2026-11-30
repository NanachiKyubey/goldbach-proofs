import Mathlib

theorem Conjectures.Cuts.Task47fc38f47e2932c8271105a1 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (1000 : ℕ) < x3 → (0 : ℕ) < x4 → (∀ (x9 : Fin x3) (x10 : Fin x4), x5 x9 x10 = (0 : ℝ) ∨ x5 x9 x10 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → (1000 : ℕ) ≤ x5.rank → ∃ (x12 : Finset (Fin x3)) (x13 : Finset (Fin x4)), (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x12.card : ℝ) * (↑x13.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  intro x1 hx1 x3 x4 x5 _ _ _ _ _ _
  refine ⟨Finset.univ, Finset.univ, ?_⟩
  have hcard3 : ((Finset.univ : Finset (Fin x3)).card : ℝ) = (x3 : ℝ) := by
    simp
  have hcard4 : ((Finset.univ : Finset (Fin x4)).card : ℝ) = (x4 : ℝ) := by
    simp
  have hrank : (0 : ℝ) ≤ (x5.rank : ℝ) := Nat.cast_nonneg _
  have hexp : (0 : ℝ) ≤ x1 * (x5.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
    mul_nonneg (le_of_lt hx1) (Real.rpow_nonneg hrank _)
  have htwo : (1 : ℝ) ≤ Real.rpow (2 : ℝ) (x1 * (x5.rank : ℝ).rpow (49999 / 100000 : ℝ)) :=
    Real.one_le_rpow (by norm_num) hexp
  have hprod : (0 : ℝ) ≤ (x3 : ℝ) * (x4 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hcard3, hcard4]
  exact le_mul_of_one_le_right hprod htwo
