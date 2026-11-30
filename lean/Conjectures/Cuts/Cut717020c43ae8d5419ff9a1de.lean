import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 任意两块内部不相交且横纵中心距均不超过 367553/400000 的单位正方形，其横纵中心距同时均不小于 394/1000（斜向分离）。
-- child 1 en: Any two interior-disjoint unit squares with |x i - x j| ≤ 367553/400000 and |y i - y j| ≤ 367553/400000 automatically satisfy 394/1000 ≤ |x i - x j| and 394/1000 ≤ |y i - y j|.
-- child 2 zh: 在方向规范化、0 号块位于 1/8 基本三角形且存在一对满足双坐标均在 [394/1000, 367553/400000] 内的斜向近邻正方形条件下，边长 467553/100000 不存在 17 块装填。
-- child 2 en: No oriented 17-square packing at side 467553/100000 exists with square zero in the fundamental eighth triangle and an explicit oblique close pair i ≠ j with both |x i - x j| and |y i - y j| in [394/1000, 367553/400000].

theorem Conjectures.Cuts.Cut717020c43ae8d5419ff9a1de
    (h₁ : ∀ (x y a b : Fin 17 → ℝ),
      (∀ i, a i ^ 2 + b i ^ 2 = 1) →
      (∀ i j, i ≠ j → ∀ X Y : ℝ,
        |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧
        |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
        ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧
          |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
      ∀ i j : Fin 17, i ≠ j →
        |x i - x j| ≤ (367553 / 400000 : ℝ) →
        |y i - y j| ≤ (367553 / 400000 : ℝ) →
        (394 / 1000 : ℝ) ≤ |x i - x j| ∧ (394 / 1000 : ℝ) ≤ |y i - y j|)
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
        (394 / 1000 : ℝ) ≤ |x i - x j| ∧ |x i - x j| ≤ (367553 / 400000 : ℝ) ∧
        (394 / 1000 : ℝ) ≤ |y i - y j| ∧ |y i - y j| ≤ (367553 / 400000 : ℝ))) :
    (¬∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (x1 (0 : Fin (17 : ℕ)) ≤ x2 (0 : Fin (17 : ℕ)) ∧ (2 : ℝ) * x2 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ)) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ (∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) ∧ ∃ (x5 : Fin (17 : ℕ)) (x6 : Fin (17 : ℕ)), x5 ≠ x6 ∧ |x1 x5 - x1 x6| ≤ (367553 / 400000 : ℝ) ∧ |x2 x5 - x2 x6| ≤ (367553 / 400000 : ℝ)) := by
  rintro ⟨x, y, a, b, htri, horient, hbox, hdisj, i, j, hij, hdx, hdy⟩
  obtain ⟨hdx_lo, hdy_lo⟩ := h₁ x y a b (fun k => (hbox k).1) hdisj i j hij hdx hdy
  exact h₂ ⟨x, y, a, b, htri, horient, hbox, hdisj, i, j, hij, hdx_lo, hdx, hdy_lo, hdy⟩
