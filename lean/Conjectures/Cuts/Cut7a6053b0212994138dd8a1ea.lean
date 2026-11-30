import Mathlib

-- child 1 zh: 排除在边长 4.661 的正方形中装入 17 个单位正方形，且每个的旋转系数都满足 |a|+|b| ≤ 1.09 的情形。
-- child 1 en: Rule out packing 17 unit squares in a square of side 4.661 when every rotation has |a|+|b| at most 1.09.
-- child 2 zh: 排除在边长 4.661 的正方形中装入 17 个单位正方形，且至少一个的旋转系数满足 |a|+|b| > 1.09 的情形。
-- child 2 en: Rule out packing 17 unit squares in a square of side 4.661 when at least one rotation has |a|+|b| greater than 1.09.

theorem Conjectures.Cuts.Cut7a6053b0212994138dd8a1ea
    (excludeShallow :
      let inside := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < 1 / 2 ∧ |(-b) * (X - x) + a * (Y - y)| < 1 / 2
      ∀ (x y a b : Fin 17 → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
          |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * (4661 / 1000 - x i) ∧
          |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * (4661 / 1000 - y i)) →
        (∀ i j, i ≠ j → ∀ X Y : ℝ,
          inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y) →
        (∀ i, |a i| + |b i| ≤ 109 / 100) → False)
    (excludeTilted :
      let inside := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < 1 / 2 ∧ |(-b) * (X - x) + a * (Y - y)| < 1 / 2
      ∀ (x y a b : Fin 17 → ℝ),
        (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
          |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * (4661 / 1000 - x i) ∧
          |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * (4661 / 1000 - y i)) →
        (∀ i j, i ≠ j → ∀ X Y : ℝ,
          inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y) →
        (∃ i, 109 / 100 < |a i| + |b i|) → False) :
    (let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2; let fits := fun (n : ℕ) (s : ℝ) => 0 ≤ s ∧ ∃ x y a b : Fin n → ℝ, (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(s-x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(s-y i)) ∧ (∀ i j, i ≠ j → ∀ X Y : ℝ, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y); ¬ fits 17 (4661/1000)) := by
  classical
  dsimp only
  intro packing
  rcases packing with ⟨_, x, y, a, b, bounds, separate⟩
  by_cases shallow : ∀ i, |a i| + |b i| ≤ (109 / 100 : ℝ)
  · exact excludeShallow x y a b bounds separate shallow
  · apply excludeTilted x y a b bounds separate
    by_contra noTilted
    apply shallow
    intro i
    exact le_of_not_gt (fun tilted => noTilted ⟨i, tilted⟩)
