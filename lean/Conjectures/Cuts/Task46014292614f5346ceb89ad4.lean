import Mathlib

theorem Conjectures.Cuts.Task46014292614f5346ceb89ad4 : (∀ (x1 : ℝ) (x2 x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x6 : Fin x3) (x7 : Fin x4), x5 x6 x7 = (0 : ℝ) ∨ x5 x6 x7 = (1 : ℝ)) → x5.rank ≤ x2 → (∀ (x8 : Matrix (Fin x4) (Fin x3) ℝ), (∀ (x9 : Fin x4) (x10 : Fin x3), x8 x9 x10 = (0 : ℝ) ∨ x8 x9 x10 = (1 : ℝ)) → x8.rank ≤ x2 → ∃ (x11 : Finset (Fin x4)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x8 x14 x16 = x13) ∧ (↑x4 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) → ∃ (x9 : Finset (Fin x3)) (x10 : Finset (Fin x4)) (x11 : ℝ), (∀ x12 ∈ x9, ∀ x14 ∈ x10, x5 x12 x14 = x11) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x9.card : ℝ) * (↑x10.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x2 : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro C R m n M hbool hrank hT
  have hT_rank : M.transpose.rank ≤ R := by
    rw [Matrix.rank_transpose]
    exact hrank
  obtain ⟨B, A, v, hmono, harea⟩ := hT M.transpose (fun j i => hbool i j) hT_rank
  refine ⟨A, B, v, fun i hi j hj => ?_, ?_⟩
  · exact hmono j hj i hi
  · calc
      (m : ℝ) * n = (n : ℝ) * m := mul_comm _ _
      _ ≤ (B.card : ℝ) * A.card * Real.rpow 2 (C * (R : ℝ).rpow (49999 / 100000 : ℝ)) := harea
      _ = (A.card : ℝ) * B.card * Real.rpow 2 (C * (R : ℝ).rpow (49999 / 100000 : ℝ)) := by ring
