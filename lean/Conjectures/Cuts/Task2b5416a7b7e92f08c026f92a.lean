import Mathlib

private noncomputable def smallCell (x : ℝ) : Fin 4 :=
  if x ≤ 5661 / 4000 then 0
  else if x ≤ 4661 / 2000 then 1
  else if x ≤ 12983 / 4000 then 2
  else 3

private lemma smallCell_diameter (x y : ℝ)
    (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 4161 / 1000)
    (hy0 : 1 / 2 ≤ y) (hy1 : y ≤ 4161 / 1000)
    (hcell : smallCell x = smallCell y) :
    |x - y| ≤ 3661 / 4000 := by
  unfold smallCell at hcell
  split_ifs at hcell <;> norm_num at hcell
  all_goals
    apply abs_le.mpr
    constructor <;> linarith

private lemma unit_envelope_lower (a b : ℝ) (hunit : a ^ 2 + b ^ 2 = 1) :
    1 ≤ |a| + |b| := by
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have ha2 := sq_abs a
  have hb2 := sq_abs b
  have hab := mul_nonneg ha hb
  by_contra! hsmall
  have hproduct : 0 < (1 - (|a| + |b|)) * (1 + (|a| + |b|)) :=
    mul_pos (sub_pos.mpr hsmall) (by positivity)
  nlinarith

private lemma rotated_coordinate_bound (a b u v : ℝ)
    (hrotation : |a| + |b| ≤ 109 / 100)
    (hu : |u| ≤ 3661 / 8000) (hv : |v| ≤ 3661 / 8000) :
    |a * u + b * v| < 1 / 2 := by
  calc
    |a * u + b * v| ≤ |a| * |u| + |b| * |v| := by
      simpa only [abs_mul] using abs_add_le (a * u) (b * v)
    _ ≤ (|a| + |b|) * (3661 / 8000) := by
      have hau := mul_le_mul_of_nonneg_left hu (abs_nonneg a)
      have hbv := mul_le_mul_of_nonneg_left hv (abs_nonneg b)
      nlinarith
    _ ≤ (109 / 100 : ℝ) * (3661 / 8000) :=
      mul_le_mul_of_nonneg_right hrotation (by norm_num)
    _ < 1 / 2 := by norm_num

private def squareInside (x y a b X Y : ℝ) : Prop :=
  |a * (X - x) + b * (Y - y)| < 1 / 2 ∧
    |(-b) * (X - x) + a * (Y - y)| < 1 / 2

private lemma midpoint_inside (x y a b X Y : ℝ)
    (hrotation : |a| + |b| ≤ 109 / 100)
    (hx : |X - x| ≤ 3661 / 8000)
    (hy : |Y - y| ≤ 3661 / 8000) :
    squareInside x y a b X Y := by
  constructor
  · exact rotated_coordinate_bound a b (X - x) (Y - y) hrotation hx hy
  · apply rotated_coordinate_bound (-b) a (X - x) (Y - y) _ hx hy
    simpa only [abs_neg, add_comm] using hrotation

private theorem small_rotation_impossible
    (x y a b : Fin 17 → ℝ)
    (hfit : ∀ i, a i ^ 2 + b i ^ 2 = 1 ∧
      |a i| + |b i| ≤ 2 * x i ∧
      |a i| + |b i| ≤ 2 * (4661 / 1000 - x i) ∧
      |a i| + |b i| ≤ 2 * y i ∧
      |a i| + |b i| ≤ 2 * (4661 / 1000 - y i))
    (hrotation : ∀ i, |a i| + |b i| ≤ 109 / 100)
    (hdisjoint : ∀ i j, i ≠ j → ∀ X Y : ℝ,
      squareInside (x i) (y i) (a i) (b i) X Y →
      ¬ squareInside (x j) (y j) (a j) (b j) X Y) : False := by
  classical
  have hcenters : ∀ i,
      1 / 2 ≤ x i ∧ x i ≤ 4161 / 1000 ∧
      1 / 2 ≤ y i ∧ y i ≤ 4161 / 1000 := by
    intro i
    obtain ⟨hunit, hxl, hxu, hyl, hyu⟩ := hfit i
    have hlower := unit_envelope_lower (a i) (b i) hunit
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  let cell : Fin 17 → Fin 4 × Fin 4 := fun i => (smallCell (x i), smallCell (y i))
  have hcollision : ∃ i j : Fin 17, i ≠ j ∧ cell i = cell j := by
    by_contra hnone
    have hinj : Function.Injective cell := by
      intro i j hij
      by_contra hne
      exact hnone ⟨i, j, hne, hij⟩
    have hcard := Fintype.card_le_of_injective cell hinj
    norm_num at hcard
  obtain ⟨i, j, hne, hcell⟩ := hcollision
  have hxcell : smallCell (x i) = smallCell (x j) := congrArg Prod.fst hcell
  have hycell : smallCell (y i) = smallCell (y j) := congrArg Prod.snd hcell
  have hx := smallCell_diameter (x i) (x j)
    (hcenters i).1 (hcenters i).2.1 (hcenters j).1 (hcenters j).2.1 hxcell
  have hy := smallCell_diameter (y i) (y j)
    (hcenters i).2.2.1 (hcenters i).2.2.2
    (hcenters j).2.2.1 (hcenters j).2.2.2 hycell
  let X : ℝ := (x i + x j) / 2
  let Y : ℝ := (y i + y j) / 2
  have hxi : |X - x i| ≤ 3661 / 8000 := by
    obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
    apply abs_le.mpr
    dsimp [X]
    constructor <;> linarith
  have hxj : |X - x j| ≤ 3661 / 8000 := by
    obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
    apply abs_le.mpr
    dsimp [X]
    constructor <;> linarith
  have hyi : |Y - y i| ≤ 3661 / 8000 := by
    obtain ⟨hylo, hyhi⟩ := abs_le.mp hy
    apply abs_le.mpr
    dsimp [Y]
    constructor <;> linarith
  have hyj : |Y - y j| ≤ 3661 / 8000 := by
    obtain ⟨hylo, hyhi⟩ := abs_le.mp hy
    apply abs_le.mpr
    dsimp [Y]
    constructor <;> linarith
  exact hdisjoint i j hne X Y
    (midpoint_inside (x i) (y i) (a i) (b i) X Y (hrotation i) hxi hyi)
    (midpoint_inside (x j) (y j) (a j) (b j) X Y (hrotation j) hxj hyj)


theorem Conjectures.Cuts.Task2b5416a7b7e92f08c026f92a : (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) → (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 → ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) → (∀ (x8 : Fin (17 : ℕ)), |x4 x8| + |x5 x8| ≤ (109 / 100 : ℝ)) → False) := by
  dsimp only
  intro x y a b hfit hdisjoint hrotation
  exact small_rotation_impossible x y a b hfit hrotation hdisjoint
