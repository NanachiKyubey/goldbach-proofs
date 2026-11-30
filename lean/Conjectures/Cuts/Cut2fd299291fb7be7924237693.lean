import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 方向对称化归约：任意 17 方块装箱可经每块自身的正方形对称（旋转 90 度与轴向反射）化为等价的、每块满足 a ≥ |b| 的装箱。
-- child 1 en: Symmetry normalization: any packing of seventeen squares can be transformed, using the symmetries of each individual tile, into an equivalent packing with a ≥ |b| for every tile.
-- child 2 zh: 边长恰为 467553/100000 时不存在方向已对称化（每块 a ≥ |b|）的 17 个两两不重叠单位正方形装箱。
-- child 2 en: No packing of seventeen pairwise non-overlapping unit squares at side length exactly 467553/100000 exists after orienting every tile so that a ≥ |b|.

theorem Conjectures.Cuts.Cut2fd299291fb7be7924237693
    (h₁ : ∀ s : ℝ,
      (∃ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
        (∀ x5 : Fin (17 : ℕ), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * (s - x1 x5) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * (s - x2 x5)) ∧
        ∀ x5 x6 : Fin (17 : ℕ), x5 ≠ x6 → ∀ x8 x9 : ℝ,
          |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧
          |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) →
          ¬ (|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧
             |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) →
      (∃ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
        (∀ x5 : Fin (17 : ℕ), x3 x5 ≥ |x4 x5|) ∧
        (∀ x5 : Fin (17 : ℕ), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * (s - x1 x5) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * (s - x2 x5)) ∧
        ∀ x5 x6 : Fin (17 : ℕ), x5 ≠ x6 → ∀ x8 x9 : ℝ,
          |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧
          |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) →
          ¬ (|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧
             |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))))
    (h₂ : ¬ ((0 : ℝ) ≤ (467553 / 100000 : ℝ) ∧
      ∃ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
        (∀ x5 : Fin (17 : ℕ), x3 x5 ≥ |x4 x5|) ∧
        (∀ x5 : Fin (17 : ℕ), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧
          |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧
        ∀ x5 x6 : Fin (17 : ℕ), x5 ≠ x6 → ∀ x8 x9 : ℝ,
          |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧
          |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) →
          ¬ (|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧
             |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ)))) :
    (¬((0 : ℝ) ≤ (467553 / 100000 : ℝ) ∧ ∃ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ)))) := by
  intro h
  obtain ⟨hpos, hp⟩ := h
  exact h₂ ⟨hpos, h₁ (467553 / 100000 : ℝ) hp⟩
