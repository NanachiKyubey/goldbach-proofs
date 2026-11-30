import Mathlib

-- Cut for L-log-rank-cut-d6b4599464717d73f5b6426f (module Conjectures.Cuts.Cut6237430d4972e0e46dfdd915).
-- child 1 zh: 冻结结论的主体。去掉末尾那个重复陈述常数正性的冗余合取项，其余不变；
--            矩阵内容全在这一支。
-- child 1 en: The body of the frozen claim. The trailing conjunct that merely repeats the
--            positivity of the constant is dropped; everything else is unchanged, so all of the
--            matrix content sits in this branch.
-- child 2 zh: 该冗余条件本身：由常数正性推出它自己。
-- child 2 en: The redundant condition itself, which follows from the constant's positivity.
-- The parent takes the body's witness and re-attaches the condition, feeding it the very
-- hypothesis that already sits in the statement.

theorem Conjectures.Cuts.Cut6237430d4972e0e46dfdd915
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)))
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1) :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ) (x4 : Matrix (Fin x2) (Fin x3) ℝ), (0 : ℕ) < x2 → (1000 : ℕ) < x2 → (0 : ℕ) < x3 → (∀ (x8 : Fin x2) (x9 : Fin x3), x4 x8 x9 = (0 : ℝ) ∨ x4 x8 x9 = (1 : ℝ)) → (1 : ℕ) ≤ x4.rank → (1000 : ℕ) ≤ x4.rank → ∃ (x11 : Finset (Fin x2)) (x12 : Finset (Fin x3)) (x13 : ℝ), (∀ x14 ∈ x11, ∀ x16 ∈ x12, x4 x14 x16 = x13) ∧ (↑x2 : ℝ) * (↑x3 : ℝ) ≤ (↑x11.card : ℝ) * (↑x12.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x4.rank : ℝ).rpow (49999 / 100000 : ℝ)) ∧ (0 : ℝ) < x1 := by
  obtain ⟨c, hc, hrest⟩ := h₁
  refine ⟨c, hc, ?_⟩
  intro x2 x3 x4 h1 h2 h3 h4 h5 h6
  obtain ⟨s, t, v, hA, hC⟩ := hrest x2 x3 x4 h1 h2 h3 h4 h5 h6
  exact ⟨s, t, v, hA, hC, h₂ c hc⟩
