import Mathlib

-- child 1 zh: 横坐标范围宽度为 3.661 且两两距离至少为 1 的五个平面点中，至少两点的纵坐标差超过 0.4。
-- child 1 en: Among five unit-separated centers in the horizontal coordinate interval from 0.5 to 4.161, two have vertical separation strictly greater than 0.4.
-- child 2 zh: 在任选五个中心的水平跨度与垂直跨度均超过 0.4 的条件下，排除含有指定近邻倾斜方块对的十七块规范装填。
-- child 2 en: Exclude a canonical seventeen-square packing with the prescribed close tilted pair under the additional constraints that every five centers span more than 0.4 on each coordinate axis.

theorem Conjectures.Cuts.Cut82696173c899edea16571bf3
    (hfive : ∀ (x y : Fin 5 → ℝ), (∀ i, 1/2 ≤ x i ∧ x i ≤ 4161/1000) → (∀ i j, i ≠ j → 1 ≤ (x i - x j)^2 + (y i - y j)^2) → ∃ i j, (2/5 : ℝ) < |y i - y j|)
    (hresidual : have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) =>   have x7 : ℝ := ((1 : ℝ) + |x3 * x5 + x4 * x6| + |x3 * x6 - x4 * x5|) / (2 : ℝ);   x7 ≤ |x3 * x1 + x4 * x2| ∨ x7 ≤ |-x4 * x1 + x3 * x2| ∨ x7 ≤ |x5 * x1 + x6 * x2| ∨ x7 ≤ |-x6 * x1 + x5 * x2|; ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),   (∀ (x6 : Fin (17 : ℕ)),       have x7 : ℝ := x4 x6 + |x5 x6|;       x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x4 x6 ∧ |x5 x6| ≤ x4 x6 ∧ x7 ≤ (2 : ℝ) * x2 x6 ∧ x7 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ x7 ≤ (2 : ℝ) * x3 x6 ∧ x7 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) →     (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → x1 (x2 x8 - x2 x7) (x3 x8 - x3 x7) (x4 x7) (x5 x7) (x4 x8) (x5 x8)) → (∀ e : Fin 5 ↪ Fin 17, (∃ i j, (2/5 : ℝ) < |x2 (e i) - x2 (e j)|) ∧ (∃ i j, (2/5 : ℝ) < |x3 (e i) - x3 (e j)|)) → ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → |x2 x9 - x2 x8| ≤ (3661 / 4000 : ℝ) → |x3 x9 - x3 x8| ≤ (3661 / 4000 : ℝ) → (109 / 100 : ℝ) < x4 x8 + |x5 x8| ∨ (109 / 100 : ℝ) < x4 x9 + |x5 x9| → False) :
    (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) =>   have x7 : ℝ := ((1 : ℝ) + |x3 * x5 + x4 * x6| + |x3 * x6 - x4 * x5|) / (2 : ℝ);   x7 ≤ |x3 * x1 + x4 * x2| ∨ x7 ≤ |-x4 * x1 + x3 * x2| ∨ x7 ≤ |x5 * x1 + x6 * x2| ∨ x7 ≤ |-x6 * x1 + x5 * x2|; ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),   (∀ (x6 : Fin (17 : ℕ)),       have x7 : ℝ := x4 x6 + |x5 x6|;       x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x4 x6 ∧ |x5 x6| ≤ x4 x6 ∧ x7 ≤ (2 : ℝ) * x2 x6 ∧ x7 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ x7 ≤ (2 : ℝ) * x3 x6 ∧ x7 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) →     (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → x1 (x2 x8 - x2 x7) (x3 x8 - x3 x7) (x4 x7) (x5 x7) (x4 x8) (x5 x8)) → ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → |x2 x9 - x2 x8| ≤ (3661 / 4000 : ℝ) → |x3 x9 - x3 x8| ≤ (3661 / 4000 : ℝ) → (109 / 100 : ℝ) < x4 x8 + |x5 x8| ∨ (109 / 100 : ℝ) < x4 x9 + |x5 x9| → False) := by
  intro sep x y a b box separated
  have width {u v : ℝ} (hu : 0 ≤ u) (h : u^2+v^2=1) : 1 ≤ u+|v| := by
    by_contra! m
    nlinarith [sq_abs v, mul_nonneg hu (abs_nonneg v),
      mul_pos (sub_pos.mpr m) (show 0 < 1+(u+|v|) by positivity)]
  have bounds (i : Fin 17) : (1/2 ≤ x i ∧ x i ≤ 4161/1000) ∧ (1/2 ≤ y i ∧ y i ≤ 4161/1000) := by
    obtain ⟨h,ha,_,hx,hX,hy,hY⟩ := box i
    have hw := width ha h
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have dist (i j : Fin 17) (hne : i ≠ j) : 1 ≤ (x j-x i)^2+(y j-y i)^2 := by
    have hi := (box i).1
    have hj := (box j).1
    have hrot : (a i*a j+b i*b j)^2+(a i*b j-b i*a j)^2 = 1 := calc
      _ = (a i^2+b i^2)*(a j^2+b j^2) := by ring
      _ = 1 := by rw [hi,hj]; norm_num
    have hsum : 1 ≤ |a i*a j+b i*b j| + |a i*b j-b i*a j| := width (abs_nonneg (a i*a j+b i*b j)) (by rw [sq_abs]; exact hrot)
    have bound : 1 ≤ (1 + |a i*a j+b i*b j| + |a i*b j-b i*a j|)/2 := by linarith
    have proj (u v : ℝ) (huv : u^2+v^2=1) (hh : 1 ≤ |u*(x j-x i)+v*(y j-y i)|) :
        1 ≤ (x j-x i)^2+(y j-y i)^2 := by
      have hcs : (u*(x j-x i)+v*(y j-y i))^2 ≤ (u^2+v^2)*((x j-x i)^2+(y j-y i)^2) := by
        nlinarith only [sq_nonneg (u*(y j-y i)-v*(x j-x i))]
      rw [huv,one_mul] at hcs
      nlinarith only [sq_abs (u*(x j-x i)+v*(y j-y i)),sq_nonneg (|u*(x j-x i)+v*(y j-y i)|-1),mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ |u*(x j-x i)+v*(y j-y i)|+1 by positivity), hcs]
    rcases separated i j hne with h|h|h|h
    · exact proj _ _ hi (bound.trans h)
    · exact proj _ _ (show (-b i)^2+(a i)^2 = 1 by nlinarith only [hi]) (bound.trans h)
    · exact proj _ _ hj (bound.trans h)
    · exact proj _ _ (show (-b j)^2+(a j)^2 = 1 by nlinarith only [hj]) (bound.trans h)
  apply hresidual x y a b box separated
  intro e
  have hd (i j : Fin 5) (h : i ≠ j) := dist (e j) (e i) (e.injective.ne h.symm)
  exact ⟨hfive (fun i => y (e i)) (fun i => x (e i)) (fun i => (bounds (e i)).2)
      (fun i j h => by simpa only [add_comm] using hd i j h),
    hfive (fun i => x (e i)) (fun i => y (e i)) (fun i => (bounds (e i)).1) hd⟩
