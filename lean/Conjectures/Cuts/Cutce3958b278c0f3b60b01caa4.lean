import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- child 1 zh: 组合核心：任意起点之后都存在一个格点集，使 2 倍格点规模加上共线三元组数不超过点数。
-- child 1 en: Combinatorial core: past any start there is a point set whose size is at least twice the
-- grid size plus the number of collinear triples.
-- child 2 zh: 常数比较：四分之七倍的格点规模不超过二倍，因此可以把常数从 2 压到四分之七。
-- child 2 en: Constant comparison: seven quarters of the grid size is at most twice it, so the
-- constant can be pushed down from 2 to seven quarters.

theorem Conjectures.Cuts.Cutce3958b278c0f3b60b01caa4
    (h₁ : ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ (2 : ℝ) * (↑x3 : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | (x5.1.1.1 < x5.1.2.1 ∨ x5.1.1.1 = x5.1.2.1 ∧ x5.1.1.2 < x5.1.2.2) ∧ (x5.1.2.1 < x5.2.1 ∨ x5.1.2.1 = x5.2.1 ∧ x5.1.2.2 < x5.2.2) ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ))
    (h₂ : ∀ (x3 : ℕ), ((7 / 4 : ℝ)) * (↑x3 : ℝ) ≤ (2 : ℝ) * (↑x3 : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | (x5.1.1.1 < x5.1.2.1 ∨ x5.1.1.1 = x5.1.2.1 ∧ x5.1.1.2 < x5.1.2.2) ∧ (x5.1.2.1 < x5.2.1 ∨ x5.1.2.1 = x5.2.1 ∧ x5.1.2.2 < x5.2.2) ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro x2
  obtain ⟨x3, hx3, x4, hx4, hbound⟩ := h₁ x2
  refine ⟨x3, hx3, x4, hx4, ?_⟩
  have hconst := h₂ x3
  linarith
