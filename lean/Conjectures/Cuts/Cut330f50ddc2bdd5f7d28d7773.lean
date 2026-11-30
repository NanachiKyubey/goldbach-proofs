import Mathlib

-- Cut for L-log-rank-cut-d1db39cc14b17eeb5980147f (module Conjectures.Cuts.Cut330f50ddc2bdd5f7d28d7773).
-- child 1 zh: 面积段。给定任意正的常数参数，原题的全部假设都能找到一组行集合与列集合，
--            其面积达到 rpow 2 (x1 * rank^0.49999) 的尺度下界；颜色暂不指定。
-- child 1 en: The area half. For any positive constant parameter, the frozen hypotheses yield a
--            row set and a column set whose area meets the rpow 2 (x1 * rank^0.49999) scale
--            bound; no colour is fixed yet.
-- child 2 zh: 单色段。任何达到该面积下界的行集合与列集合都能被赋予同一个常数值，
--            从而成为单色矩形。
-- child 2 en: The monochromatic half. Any pair of sets meeting that area bound can be assigned a
--            single constant value, giving a monochromatic rectangle.
-- The parent fixes x1 = 1, takes the sets from the first half and the colour from the second.

theorem Conjectures.Cuts.Cut330f50ddc2bdd5f7d28d7773
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)), (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∀ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)), (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) → ∃ (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13)) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  refine ⟨(1 : ℝ), by norm_num, ?_⟩
  intro x2 x3 x4 h1 h2 h3 h4 h5 h6
  obtain ⟨s, t, hsC⟩ := h₁ (1 : ℝ) (by norm_num) x2 x3 x4 h1 h2 h3 h4 h5 h6
  obtain ⟨c, hsA⟩ := h₂ (1 : ℝ) (by norm_num) x2 x3 x4 h1 h2 h3 h4 h5 h6 s t hsC
  exact ⟨s, t, c, hsA, hsC⟩
