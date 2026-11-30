import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 任意 17 个内部两两不相交的单位正方形，其任意两块中心欧氏距离平方至少为 1。
-- child 1 en: Any 17 interior-disjoint unit squares have pairwise squared center distance at least 1.
-- child 2 zh: 在 0 号正方形位于 1/8 基本三角形、每块满足 a i ≥ |b i| 且任意两块中心距平方至少为 1 的条件下，边长 467553/100000 不存在 17 个单位正方形装填。
-- child 2 en: No 17-square packing at side 467553/100000 exists with square zero in the fundamental eighth triangle, every tile oriented with a i ≥ |b i|, and pairwise squared center distance at least 1.

theorem Conjectures.Cuts.Cutfb3ac6bfcffb714902a04272
    (h₁ : ∀ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ^ 2 + b i ^ 2 = 1) →
      (∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
      ∀ i j, i ≠ j → (1 : ℝ) ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2)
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
      (∀ i j, i ≠ j → (1 : ℝ) ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2)) :
    (¬∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) ∧ (x1 (0 : Fin (17 : ℕ)) ≤ x2 (0 : Fin (17 : ℕ)) ∧ (2 : ℝ) * x2 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ)) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) := by
  rintro ⟨x, y, a, b, horient, htri, hbox, hdisj⟩
  exact h₂ ⟨x, y, a, b, horient, htri, hbox, hdisj, h₁ x y a b (fun i => (hbox i).1) hdisj⟩
