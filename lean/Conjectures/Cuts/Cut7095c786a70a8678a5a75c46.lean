import Mathlib

-- child 1 zh: 冻结的布尔矩阵近似单色矩形结论，附加 x1 > 0 的冗余条件。
-- child 1 en: Frozen Boolean-matrix approximate monochromatic-rectangle conclusion, plus redundant x1 > 0.
-- child 2 zh: 同一结论，附加 0 ≤ x2 的冗余条件。
-- child 2 en: Same conclusion, plus redundant 0 ≤ x2.

theorem Conjectures.Cuts.Cut7095c786a70a8678a5a75c46
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ 0 ≤ x2) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ))) := by
  obtain ⟨c, hc, h⟩ := h₁
  refine ⟨c, hc, ?_⟩
  intro m n A hm0 hm1000 hn0 hbool hr1
  obtain ⟨R, C, v, hv, herr, hsize, hred⟩ := h m n A hm0 hm1000 hn0 hbool hr1
  exact ⟨R, C, v, hv, herr, hsize⟩
