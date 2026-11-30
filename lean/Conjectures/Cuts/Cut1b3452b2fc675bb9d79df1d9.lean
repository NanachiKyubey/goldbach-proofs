import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 通过沿两条中线反射，将 0 号正方形的中心移至左下象限。
-- child 1 en: Reflect the packing across the midlines as needed to place square zero in the lower-left quadrant.
-- child 2 zh: 0 号正方形的中心位于左下象限时，不存在满足条件的摆放。
-- child 2 en: No valid packing has the center of square zero in the lower-left quadrant.

theorem Conjectures.Cuts.Cut1b3452b2fc675bb9d79df1d9
  (h₁ :
    (∃ (x y a b : Fin 17 → ℝ),
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧ |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    ∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧ |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧ |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) →
    ∃ (x y a b : Fin 17 → ℝ),
    (2 * x 0 ≤ (467553 / 100000 : ℝ) ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧ |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    ∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧ |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧ |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ)))
  (h₂ :
    ¬ ∃ (x y a b : Fin 17 → ℝ),
    (2 * x 0 ≤ (467553 / 100000 : ℝ) ∧ 2 * y 0 ≤ (467553 / 100000 : ℝ)) ∧
    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - x i) ∧ |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * ((467553 / 100000 : ℝ) - y i)) ∧
    ∀ i j, i ≠ j → ∀ X Y : ℝ,
      |a i * (X - x i) + b i * (Y - y i)| < (1 / 2 : ℝ) ∧ |-b i * (X - x i) + a i * (Y - y i)| < (1 / 2 : ℝ) →
      ¬(|a j * (X - x j) + b j * (Y - y j)| < (1 / 2 : ℝ) ∧ |-b j * (X - x j) + a j * (Y - y j)| < (1 / 2 : ℝ))) : (¬((0 : ℝ) ≤ (467553 / 100000 : ℝ) ∧ ∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ)))) := by
  rintro ⟨_, hpack⟩
  exact h₂ (h₁ hpack)
