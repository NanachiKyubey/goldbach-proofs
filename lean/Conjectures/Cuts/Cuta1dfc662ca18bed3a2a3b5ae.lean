import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 边长 467553/100000 的正方形内任意 17 个满足壁距约束的单位正方形，按 4×4 十六宫格鸽巢原理必存在两块不同正方形，其中心横纵坐标差均不超过 367553/400000。
-- child 1 en: By the 4x4 16-cell pigeonhole principle on the inner center box, any 17 unit squares satisfying the wall inequalities in a square of side 467553/100000 contain two distinct squares with |x i - x j| ≤ 367553/400000 and |y i - y j| ≤ 367553/400000.
-- child 2 zh: 在方向规范化、0 号块位于 1/8 基本三角形且显式存在一对中心横纵坐标差均不超过 367553/400000 的近邻正方形的条件下，边长 467553/100000 不存在 17 块装填。
-- child 2 en: No oriented 17-square packing at side 467553/100000 exists with square zero in the fundamental eighth triangle and an explicit close pair i ≠ j satisfying |x i - x j| ≤ 367553/400000 and |y i - y j| ≤ 367553/400000.

theorem Conjectures.Cuts.Cuta1dfc662ca18bed3a2a3b5ae
  (h₁ : ∀ (x y a b : Fin 17 → ℝ),
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) →
    ∃ i j : Fin 17, i ≠ j ∧
      |x i - x j| ≤ (367553 / 400000 : ℝ) ∧
      |y i - y j| ≤ (367553 / 400000 : ℝ))
  (h₂ : ¬∃ (x y a b : Fin 17 → ℝ),
    (x 0 ≤ y 0 ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ≥ |b i|) ∧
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
    (∃ i j : Fin 17, i ≠ j ∧
      |x i - x j| ≤ (367553 / 400000 : ℝ) ∧
      |y i - y j| ≤ (367553 / 400000 : ℝ))) :
  (¬∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (x1 (0 : Fin (17 : ℕ)) ≤ x2 (0 : Fin (17 : ℕ)) ∧ (2 : ℝ) * x2 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ)) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) := by
  rintro ⟨x, y, a, b, htri, horient, hbox, hdisj⟩
  exact h₂ ⟨x, y, a, b, htri, horient, hbox, hdisj, h₁ x y a b hbox⟩
