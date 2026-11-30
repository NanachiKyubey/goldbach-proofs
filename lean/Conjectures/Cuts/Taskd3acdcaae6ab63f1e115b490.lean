import Mathlib

theorem Conjectures.Cuts.Taskd3acdcaae6ab63f1e115b490 : (∀ (x1 : ℝ) (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (∀ (x5 : Fin x2) (x6 : Fin x3), x4 x5 x6 = (0 : ℝ) ∨ x4 x5 x6 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (∀ (x7 : Matrix (Fin x3) (Fin x2) ℝ), (∀ (x8 : Fin x3) (x9 : Fin x2), x7 x8 x9 = (0 : ℝ) ∨ x7 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x7.rank → x7.rank = x4.rank → ∃ (x11 : Finset (Fin x3)) (x12 : Finset (Fin x2)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x7 x14 x16 = x13) ∧ (↑x3 : ℝ) * (↑x2 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x7.rank : ℝ).rpow (49999 / 100000 : ℝ))) → ∃ (x8 : Finset (Fin x2)) (x9 : Finset (Fin x3)) (x10 : ℝ), (∀ x11 ∈ x8, ∀ x13 ∈ x9, x4 x11 x13 = x10) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x8.card : ℝ) * (↑x9.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  intro x1 m n M h01 hrank H
  obtain ⟨A, B, v, hmono, hcover⟩ := H M.transpose (fun i j => h01 j i)
    (by rw [Matrix.rank_transpose]; exact hrank)
    (by rw [Matrix.rank_transpose])
  refine ⟨B, A, v, ?_, ?_⟩
  · intro i hi j hj
    exact hmono j hj i hi
  · rw [Matrix.rank_transpose] at hcover
    linarith [hcover]
