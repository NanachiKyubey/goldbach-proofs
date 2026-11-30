import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 质量归一化（无条件版）：对任意满足装填与内部不交且存在倾斜方块的配置，可经竖直或水平反射得到等价配置，使其中心总 x 质量与总 y 质量均不超过容器面积的一半。
-- child 1 en: Unconditional mass normalization: from any interior-disjoint packing with at least one tilted square, a vertical or horizontal reflection yields an equivalent packing whose total x-mass and total y-mass are each at most half of the container area.
-- child 2 zh: 在边长 4.661 下排除满足装填、内部不交、存在倾斜方块、且总 x 质量与总 y 质量均不超过一半的十七方块配置。
-- child 2 en: Rule out seventeen-square packings at side 4.661 that are interior-disjoint, contain a tilted square, and have total x-mass and total y-mass each at most half of the container area.

theorem Conjectures.Cuts.Cutc1346d3ac42691dfc6d021a4
    (h₁ :
      let ins : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
      let fit : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
            |a i| + |b i| ≤ (2 : ℝ) * x i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ (2 : ℝ) * y i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i);
      let dis : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            ins (x i) (y i) (a i) (b i) X Y → ¬ ins (x j) (y j) (a j) (b j) X Y;
      ∀ (x y a b : Fin (17 : ℕ) → ℝ),
        fit x y a b → dis x y a b →
        (∃ i, (109 / 100 : ℝ) < |a i| + |b i|) →
        ∃ (x' y' a' b' : Fin (17 : ℕ) → ℝ),
          fit x' y' a' b' ∧ dis x' y' a' b' ∧
          (∃ i, (109 / 100 : ℝ) < |a' i| + |b' i|) ∧
          ((∑ i, x' i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) ∧
          ((∑ i, y' i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2))
    (h₂ :
      let ins : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
        |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
      let fit : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i, a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ) ∧
            |a i| + |b i| ≤ (2 : ℝ) * x i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
            |a i| + |b i| ≤ (2 : ℝ) * y i ∧
            |a i| + |b i| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i);
      let dis : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop :=
        fun x y a b =>
          ∀ i j, i ≠ j → ∀ X Y : ℝ,
            ins (x i) (y i) (a i) (b i) X Y → ¬ ins (x j) (y j) (a j) (b j) X Y;
      ∀ (x y a b : Fin (17 : ℕ) → ℝ),
        fit x y a b → dis x y a b →
        (∃ i, (109 / 100 : ℝ) < |a i| + |b i|) →
        ((∑ i, x i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) →
        ((∑ i, y i) ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / 2) → False) :
    (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) → (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 → ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) → (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8|) → False) := by
  classical
  dsimp only
  intro x y a b hfit hdis ht
  obtain ⟨x', y', a', b', hfit', hdis', ht', hxm, hym⟩ := h₁ x y a b hfit hdis ht
  exact h₂ x' y' a' b' hfit' hdis' ht' hxm hym
