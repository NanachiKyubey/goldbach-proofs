import Mathlib

-- Cut for L-log-rank-cut-b425e9c421d7f78e6a728147 (module Conjectures.Cuts.Cutcc2912fb25ec2c70b16710fb).
-- child 1 zh: 冻结结论的主体。去掉末尾那个冗余的非负条件，其余假设与三个结论部分不变；
--            本题真正的矩阵内容全部在这一支。
-- child 1 en: The body of the frozen claim. The trailing redundant non-negativity condition is
--            dropped; the hypotheses and the three conclusions are unchanged, so this branch
--            carries all of the matrix content.
-- child 2 zh: 冗余条件本身：任意自然数都非负，与矩阵无关。
-- child 2 en: The redundant condition itself: every natural number is nonnegative, independently
--            of the matrix.
-- The parent takes the body's witness triple and conjoins the arithmetic fact.

theorem Conjectures.Cuts.Cutcc2912fb25ec2c70b16710fb
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x2 : ℕ), (0 : ℕ) ≤ x2) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → ∃ (x10 : Finset (Fin x2)) (x11 : Finset (Fin x3)) (x12 : ℝ), (x12 = (0 : ℝ) ∨ x12 = (1 : ℝ)) ∧ (4 : ℕ) * (x4.rank + (1 : ℕ)) * {x13 ∈ x10.product x11 | x4 x13.1 x13.2 ≠ x12}.card ≤ x10.card * x11.card ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x10.card : ℝ) * (↑x11.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℕ) ≤ x2 := by
  obtain ⟨c, hc, hrest⟩ := h₁
  refine ⟨c, hc, ?_⟩
  intro x2 x3 x4 h1 h2 h3 h4 h5
  obtain ⟨w1, w2, w3, hA, hB, hC⟩ := hrest x2 x3 x4 h1 h2 h3 h4 h5
  exact ⟨w1, w2, w3, hA, hB, hC, h₂ x2⟩
