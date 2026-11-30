import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 对规范化 17 正方形装箱施加二面体群 D4 反射对称，在保持 a ≥ |b| 的前提下将 0 号正方形中心移入 1/8 基本三角形区域。
-- child 1 en: Apply dihedral D4 reflections preserving the normalized orientation a ≥ |b| to move square zero into the fundamental eighth triangle x 0 ≤ y 0 and 2 y 0 ≤ L.
-- child 2 zh: 在规范化且 0 号正方形中心位于 1/8 基本三角形区域的条件下，边长 467553/100000 不存在合法装填。
-- child 2 en: No normalized 17-square packing at side 467553/100000 exists with square zero in the fundamental eighth triangle x 0 ≤ y 0 and 2 y 0 ≤ L.

theorem Conjectures.Cuts.Cuta519a4494b4f396ce5b4c838
    (h₁ : (∃ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ a i ≥ |b i| ∧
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
        (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧ (
          (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ a i ≥ |b i| ∧
            |a i| + |b i| ≤ 2 * x i ∧
            |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ 2 * y i ∧
            |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
            |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
            ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
              |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))))
    (h₂ : ¬ ∃ (x y a b : Fin 17 → ℝ),
        (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧ (
          (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ a i ≥ |b i| ∧
            |a i| + |b i| ≤ 2 * x i ∧
            |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ 2 * y i ∧
            |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
            |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
            ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
              |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ)))) : (¬∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ x3 x5 ≥ |x4 x5| ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) := by
  intro hpack
  exact h₂ (h₁ hpack)
