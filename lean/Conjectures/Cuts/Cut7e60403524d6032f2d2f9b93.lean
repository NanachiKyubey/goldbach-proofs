import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 利用正方形容器的二面体对称，把贴任一墙带的倾斜见证归一化到左墙带：满足装填与内部不交且存在贴墙带倾斜方块的配置，必有对称等价配置使其倾斜见证贴左墙带。
-- child 1 en: Use the dihedral symmetry of the square container to normalize the tilted wall witness to the left wall band: any interior-disjoint packing with a tilted square touching some wall band has a symmetrically equivalent configuration whose tilted witness touches the left wall band.
-- child 2 zh: 在边长 4.661 的正方形中排除满足装填与内部不交、且存在倾斜方块贴左墙带的配置。
-- child 2 en: Rule out interior-disjoint packings at side 4.661 with a tilted square touching the left wall band.

theorem Conjectures.Cuts.Cut7e60403524d6032f2d2f9b93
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
        (∃ i, (109 / 100 : ℝ) < |a i| + |b i| ∧
          (x i ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x i ≤ (1 : ℝ) ∨
           y i ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - y i ≤ (1 : ℝ))) →
        ∃ (x' y' a' b' : Fin (17 : ℕ) → ℝ),
          fit x' y' a' b' ∧ dis x' y' a' b' ∧
          (∃ j, (109 / 100 : ℝ) < |a' j| + |b' j| ∧ x' j ≤ (1 : ℝ)))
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
        (∃ j, (109 / 100 : ℝ) < |a j| + |b j| ∧ x j ≤ (1 : ℝ)) → False) :
    (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) → (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 → ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) → (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8| ∧ (x2 x8 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x2 x8 ≤ (1 : ℝ) ∨ x3 x8 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x3 x8 ≤ (1 : ℝ))) → False) := by
  classical
  dsimp only
  intro x y a b hfit hdis hw
  obtain ⟨x', y', a', b', hfit', hdis', hw'⟩ := h₁ x y a b hfit hdis hw
  exact h₂ x' y' a' b' hfit' hdis' hw'
