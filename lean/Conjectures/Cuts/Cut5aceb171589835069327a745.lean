import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 对任意满足 a i ≥ |b i|、单位圆方向与四壁支撑不等式的 17 块单位正方形，每块均满足 a i ^ 2 ≥ 1/2 且中心位于距四壁至少 1/2 的内盒内。
-- child 1 en: Every oriented unit square satisfying a i ≥ |b i|, a i ^ 2 + b i ^ 2 = 1, and the four wall inequalities satisfies a i ^ 2 ≥ 1/2 and keeps its center at distance at least 1/2 from all four walls.
-- child 2 zh: 附加每块倾角下界 a i ^ 2 ≥ 1/2 与中心距四壁至少 1/2 的内盒约束后，边长 467553/100000 不存在 17 个单位正方形装填。
-- child 2 en: No 17-square packing at side 467553/100000 exists with square zero in the fundamental eighth triangle, oriented tiles, pairwise squared center distance at least 1, a i ^ 2 ≥ 1/2, and all centers at distance at least 1/2 from every wall.

theorem Conjectures.Cuts.Cut5aceb171589835069327a745
  (h₁ : ∀ (x y a b : Fin 17 → ℝ),
    (∀ i, a i ≥ |b i|) →
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) →
    ∀ i, (1 / 2 : ℝ) ≤ a i ^ 2 ∧
      (1 / 2 : ℝ) ≤ x i ∧ x i ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ y i ∧ y i ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ))
  (h₂ : ¬∃ (x y a b : Fin 17 → ℝ),
    (∀ i, a i ≥ |b i|) ∧
    (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    (∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
      |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
        |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) ∧
    (∀ i j, i ≠ j → (1 : ℝ) ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2) ∧
    (∀ i, (1 / 2 : ℝ) ≤ a i ^ 2 ∧
      (1 / 2 : ℝ) ≤ x i ∧ x i ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) ≤ y i ∧ y i ≤ (467553 / 100000 : ℝ) - (1 / 2 : ℝ))) : (¬∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) ∧ (x1 (0 : Fin (17 : ℕ)) ≤ x2 (0 : Fin (17 : ℕ)) ∧ (2 : ℝ) * x2 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ)) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ (∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → (1 : ℝ) ≤ (x1 x5 - x1 x6) ^ (2 : ℕ) + (x2 x5 - x2 x6) ^ (2 : ℕ)) := by
  rintro ⟨x, y, a, b, horient, htri, hbox, hdisj, hsep⟩
  exact h₂ ⟨x, y, a, b, horient, htri, hbox, hdisj, hsep, h₁ x y a b horient hbox⟩
