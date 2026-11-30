import Mathlib

-- Cut for L-log-rank-cut-fcbe80961a3ad92196ed0b7f (module Conjectures.Cuts.Cut808f171ef09d2ea59cf951a2).
-- child 1 zh: 冻结结论的主体。去掉末尾那个冗余的非负条件，其余假设和结论不变；
--            这是本题真正的数学内容。
-- child 1 en: The body of the frozen claim. The trailing redundant non-negativity condition is
--            dropped and everything else is unchanged; this branch carries all of the real
--            mathematical content.
-- child 2 zh: 冗余条件本身：任意自然数都非负，与矩阵无关。
-- child 2 en: The redundant condition itself: every natural number is nonnegative, independently
--            of the matrix.
-- The parent takes the body's witness and conjoins the arithmetic fact.

theorem Conjectures.Cuts.Cut808f171ef09d2ea59cf951a2
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x2 : ℕ), (0 : ℕ) ≤ x2) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℕ) ≤ x2 := by
  obtain ⟨c, hc, hrest⟩ := h₁
  refine ⟨c, hc, ?_⟩
  intro x2 x3 x4 h1 h2 h3 h4 h5 h6
  obtain ⟨s, t, v, hA, hC⟩ := hrest x2 x3 x4 h1 h2 h3 h4 h5 h6
  exact ⟨s, t, v, hA, hC, h₂ x2⟩
