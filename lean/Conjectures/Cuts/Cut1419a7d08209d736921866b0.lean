import Mathlib

-- child 1 zh: 宽度均为 3.661 的中心方框内，十七个中心有一对的两坐标差绝对值都至多 3661/4000。
-- child 1 en: In the center box of side 3.661, two of any seventeen centers differ by at most 3661/4000 in both coordinates.
-- child 2 zh: 在边长 4.661 的规范装填中，排除两坐标差都至多 3661/4000 且至少一个成员投影宽度超过 1.09 的指定方块对。
-- child 2 en: Exclude a canonical packing containing a pair close to within 3661/4000 in both coordinates with projection width above 1.09 on at least one member of that pair.

theorem Conjectures.Cuts.Cut1419a7d08209d736921866b0
    (hclose : ∀ (x y : Fin 17 → ℝ), (∀ i, 1/2 ≤ x i ∧ x i ≤ 4161/1000 ∧ 1/2 ≤ y i ∧ y i ≤ 4161/1000) → ∃ i j, i ≠ j ∧ |x j-x i| ≤ 3661/4000 ∧ |y j-y i| ≤ 3661/4000)
    (hlocal : have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),   (∀ (x10 : Fin (17 : ℕ)),       have x11 : ℝ := x8 x10 + |x9 x10|;       x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x8 x10 ∧ |x9 x10| ≤ x8 x10 ∧ x11 ≤ (2 : ℝ) * x6 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x11 ≤ (2 : ℝ) * x7 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10)) →     (∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x5 (x6 x12 - x6 x11) (x7 x12 - x7 x11) (x8 x11) (x9 x11) (x8 x12) (x9 x12)) → ∀ i j : Fin 17, i ≠ j → |x6 j-x6 i| ≤ 3661/4000 → |x7 j-x7 i| ≤ 3661/4000 → (109/100 < x8 i + |x9 i| ∨ 109/100 < x8 j + |x9 j|) → False) :
    (have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x3 - (13000 : ℕ) * (x3 / (13000 : ℕ)); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (28561000000000000 : ℕ) ^ (↑x4 : ℕ);     (↑(x3 x7) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x3 (x7 / (13000 : ℕ))) : ℝ) ∧ (↑(x3 (x7 / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x3 (x7 / (2197000000000 : ℕ))) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),   (∀ (x10 : Fin (17 : ℕ)),       have x11 : ℝ := x8 x10 + |x9 x10|;       x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x8 x10 ∧ |x9 x10| ≤ x8 x10 ∧ x11 ≤ (2 : ℝ) * x6 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x11 ≤ (2 : ℝ) * x7 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10)) →     (∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x5 (x6 x12 - x6 x11) (x7 x12 - x7 x11) (x8 x11) (x9 x11) (x8 x12) (x9 x12)) → (∃ (x12 : Fin (17 : ℕ)), (109 / 100 : ℝ) < x8 x12 + |x9 x12|) → (¬∀ (x13 : Fin (17 : ℕ)), x4 x13 (x6 x13 + (3 / 400 : ℝ)) (x7 x13 + (3 / 400 : ℝ))) → False) := by
  have lOne {a b : ℝ} (ha : 0 ≤ a) (hab : a^2+b^2=1) : 1 ≤ a+|b| := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+(a+|b|) by positivity), sq_abs b, mul_nonneg ha (abs_nonneg b)]

  have projection {a b dx dy : ℝ} (hwidth : |a|+|b| ≤ 109/100)
      (hx : |dx| ≤ 3661/4000) (hy : |dy| ≤ 3661/4000) : |a*dx+b*dy| < 1 := by
    calc
      |a*dx+b*dy| ≤ |a| * |dx|+|b| * |dy| := by simpa only [abs_mul] using abs_add_le (a*dx) (b*dy)
      _ ≤ |a| * (3661/4000)+|b| * (3661/4000) := add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      _ < 1 := by linarith

  intro _ _ _ _ _ x y a b box sep _ _
  have hbnd (i : Fin 17) : 1/2 ≤ x i ∧ x i ≤ 4161/1000 ∧ 1/2 ≤ y i ∧ y i ≤ 4161/1000 := by
    obtain ⟨hu, ha, _, hx, hX, hy, hY⟩ := box i
    have hh := lOne ha hu
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨i,j,hij,hx,hy⟩ := hclose x y hbnd
  apply hlocal x y a b box sep i j hij hx hy
  by_contra! small
  obtain ⟨hui, hai, _⟩ := box i
  obtain ⟨huj, haj, _⟩ := box j
  have hu : (a i*a j+b i*b j)^2+(a i*b j-b i*a j)^2 = 1 := calc
    _ = (a i^2+b i^2)*(a j^2+b j^2) := by ring
    _ = 1 := by rw [hui,huj]; norm_num
  have hn : 1 ≤ |a i*a j+b i*b j|+|a i*b j-b i*a j| :=
    lOne (abs_nonneg _) (by rw [sq_abs]; exact hu)
  have hi : |a i|+|b i| ≤ 109/100 := by simpa only [abs_of_nonneg hai] using small.1
  have hj : |a j|+|b j| ≤ 109/100 := by simpa only [abs_of_nonneg haj] using small.2
  have hir : |-b i|+|a i| ≤ 109/100 := by simpa only [abs_neg,add_comm] using hi
  have hjr : |-b j|+|a j| ≤ 109/100 := by simpa only [abs_neg,add_comm] using hj
  rcases sep i j hij with h|h|h|h
  · linarith [projection hi hx hy]
  · linarith [projection hir hx hy]
  · linarith [projection hj hx hy]
  · linarith [projection hjr hx hy]
