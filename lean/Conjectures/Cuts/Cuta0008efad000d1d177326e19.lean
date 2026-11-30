import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 利用正方形的二面体群 D4 对称性（中线反射与对角线反射），在保持每块方向条件 a ≥ |b| 的同时将 0 号正方形中心移入 1/8 基本三角形区域 x 0 ≤ y 0 且 2 y 0 ≤ L。
-- child 1 en: Apply dihedral D4 symmetries (midline and diagonal reflections) preserving a ≥ |b| to move the center of square zero into the fundamental eighth triangle x 0 ≤ y 0 and 2 y 0 ≤ L.
-- child 2 zh: 在方向对称化（a ≥ |b|）且 0 号正方形中心位于基本三角形区域 x 0 ≤ y 0 且 2 y 0 ≤ L 的条件下，不存在 17 个单位正方形的合法装箱。
-- child 2 en: No oriented (a ≥ |b|) packing of 17 unit squares at side 467553/100000 exists with square zero centered in the fundamental eighth triangle x 0 ≤ y 0 and 2 y 0 ≤ L.

theorem Conjectures.Cuts.Cuta0008efad000d1d177326e19
    (h₁ : (∃ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ≥ |b i|) ∧
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      ∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
      ∃ (x y a b : Fin 17 → ℝ),
      (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
      (∀ i, a i ≥ |b i|) ∧
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      ∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ)))
    (h₂ : ¬ ∃ (x y a b : Fin 17 → ℝ),
      (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
      (∀ i, a i ≥ |b i|) ∧
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
        |a i| + |b i| ≤ 2 * x i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
        |a i| + |b i| ≤ 2 * y i ∧
        |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
      ∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) : (¬((0 : ℝ) ≤ (467553 / 100000 : ℝ) ∧ ∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ)))) := by
  rintro ⟨_, hpack⟩
  exact h₂ (h₁ hpack)
