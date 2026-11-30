import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Cast.Lemmas

-- child 1 zh: 固定常数：任意起点之后都存在一个格点集，使 3/2 加 1/4 倍的格点规模加上行、列超额与共线三元组数不超过点数。
-- child 1 en: Fixed constant: past any start there is a point set whose size is at least 3/2 plus
-- 1/4 times the grid size plus the row and column excess and the number of collinear triples.
-- child 2 zh: 常数为正：1/4 为正，因此它可以作为结论要求的常数。
-- child 2 en: The constant is positive: 1/4 is positive, so it can serve as the constant demanded
-- by the conclusion.

theorem Conjectures.Cuts.Cutf0c88be488fd8c77500471d1
    (h₁ : ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ ((3 / 2 : ℝ) + (1 / 4 : ℝ)) * (↑x3 : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.1 = x5}.card - (2 : ℕ))) : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.2 = x5}.card - (2 : ℕ))) : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ))
    (h₂ : (0 : ℝ) < (1 / 4 : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.1 = x5}.card - (2 : ℕ))) : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.2 = x5}.card - (2 : ℕ))) : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)) := by
  exact ⟨(1 / 4 : ℝ), h₂, h₁⟩
