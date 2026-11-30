import Mathlib

-- Cut for L-log-rank-cut-0faae57826f42c51141741ab (module Conjectures.Cuts.Cutf60c7ad43eb3f72ea824cce6).
-- child 1 zh: 冻结结论的主体。去掉末尾那个重复陈述常数正性的冗余合取项，其余不变；
--            矩阵与密度内容全在这一支。
-- child 1 en: The body of the frozen claim. The trailing conjunct that merely repeats the
--            positivity of the constant is dropped; the matrix and density content stays here.
-- child 2 zh: 该冗余条件本身，由常数正性直接推出。
-- child 2 en: The redundant condition itself, immediate from the constant's positivity.
-- The parent takes the body's witness triple and re-attaches the condition with hc.

theorem Conjectures.Cuts.Cutf60c7ad43eb3f72ea824cce6
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1 := by
  obtain ⟨c, hc, hrest⟩ := h₁
  refine ⟨c, hc, ?_⟩
  intro x2 x3 x4 h1 h2 h3 h4 h5
  obtain ⟨w1, w2, w3, hA, hB, hC⟩ := hrest x2 x3 x4 h1 h2 h3 h4 h5
  exact ⟨w1, w2, w3, hA, hB, hC, h₂ c hc⟩
