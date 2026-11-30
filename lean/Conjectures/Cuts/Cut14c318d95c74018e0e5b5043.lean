import Mathlib.Basic.Real.Basic

-- Decomposition of L-square-packing-cut-7034ad3cadc910424151bb61 by boundary strip versus interior core placement of tilted squares.
-- child 1 zh: 在边长 4661/1000 的正方形内，不存在 17 个内部互不相交的单位正方形装填，使得其中至少有一块满足 |a|+|b| > 109/100 且中心落在距边界不超过 1 的贴边带内。
-- child 1 en: No packing of seventeen pairwise interior-disjoint unit squares in a square of side 4661/1000 contains a tilted square with |a|+|b| > 109/100 whose center lies within distance 1 of a container wall.
-- child 2 zh: 在边长 4661/1000 的正方形内，不存在 17 个内部互不相交的单位正方形装填，使得至少有一块满足 |a|+|b| > 109/100 且所有满足该倾斜条件的方块中心均严格位于距四边大于 1 的内核心区。
-- child 2 en: No packing of seventeen pairwise interior-disjoint unit squares in a square of side 4661/1000 has at least one tilted square with |a|+|b| > 109/100 while every such tilted square has center at distance strictly greater than 1 from all four container walls.

theorem Conjectures.Cuts.Cut14c318d95c74018e0e5b5043
    (h₁ :
      have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) =>
        |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧
        |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ);
      ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ (x6 : Fin (17 : ℕ)),
          x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) →
        (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ),
          x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 →
          ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) →
        (∃ (x8 : Fin (17 : ℕ)),
          (109 / 100 : ℝ) < |x4 x8| + |x5 x8| ∧
          (x2 x8 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x2 x8 ≤ (1 : ℝ) ∨
           x3 x8 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x3 x8 ≤ (1 : ℝ))) →
        False)
    (h₂ :
      have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) =>
        |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧
        |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ);
      ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ (x6 : Fin (17 : ℕ)),
          x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) →
        (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ),
          x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 →
          ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) →
        (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8|) →
        (∀ (x8 : Fin (17 : ℕ)),
          (109 / 100 : ℝ) < |x4 x8| + |x5 x8| →
          (1 : ℝ) < x2 x8 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x2 x8 ∧
          (1 : ℝ) < x3 x8 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x3 x8) →
        False) :
    (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) → (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 → ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) → (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8|) → False) := by
  dsimp only
  intro x2 x3 x4 x5 hbox hdisj htilt
  by_cases hbound : ∃ (x8 : Fin (17 : ℕ)),
      (109 / 100 : ℝ) < |x4 x8| + |x5 x8| ∧
      (x2 x8 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x2 x8 ≤ (1 : ℝ) ∨
       x3 x8 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x3 x8 ≤ (1 : ℝ))
  · exact h₁ x2 x3 x4 x5 hbox hdisj hbound
  · refine h₂ x2 x3 x4 x5 hbox hdisj htilt (fun i hi => ?_)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact lt_of_not_ge (fun h => hbound ⟨i, hi, Or.inl h⟩)
    · exact lt_of_not_ge (fun h => hbound ⟨i, hi, Or.inr (Or.inl h)⟩)
    · exact lt_of_not_ge (fun h => hbound ⟨i, hi, Or.inr (Or.inr (Or.inl h))⟩)
    · exact lt_of_not_ge (fun h => hbound ⟨i, hi, Or.inr (Or.inr (Or.inr h))⟩)
