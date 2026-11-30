import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661
-- child 1 zh: 排除满足原装填约束且第 13 块旋转分量绝对值之和大于11/10的布局。
-- child 1 en: Exclude layouts satisfying the original packing constraints where the sum of absolute rotation components of square 13 exceeds 11/10.
-- child 2 zh: 排除满足原装填约束且第 13 块旋转分量绝对值之和不超过 11/10、第 15 块超过 11/10 的布局。
-- child 2 en: Exclude such packings where the sum of absolute rotation components is at most 11/10 for square 13 and exceeds 11/10 for square 15.
-- child 3 zh: 排除满足原装填约束且第 13、15 块旋转分量绝对值之和各不超过 11/10、第 16 块超过 11/10 的布局。
-- child 3 en: Exclude such packings where the sums of absolute rotation components for squares 13 and 15 are each at most 11/10 and the sum for square 16 exceeds 11/10.

theorem Conjectures.Cuts.Cut4bde05458cc0aee6cd311621 (h0 : (let x2 (u v : ℝ) := let m := min v (1169/250-v); 143 ≤ 100*u ∧ u ≤ m ∧ 74475237 ≤ -1448175*u + 38311375*m; have x3 : ℕ := (13000 : ℕ); have x4 : ℕ → ℝ → ℝ → Prop := fun (x4 : ℕ) (x5 x6 : ℝ) =>   if x4 < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ x4;     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if x4 = (13 : ℕ) then x2 x5 x6 else if x4 = (14 : ℕ) then x2 x6 x5 else if x4 = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; have x6 : ℝ := (4661 / 1000 : ℝ); ∀ (x7 x8 x9 x10 : Fin (17 : ℕ) → ℝ),   (∀ (x11 : Fin (17 : ℕ)),       have x12 : ℝ := x9 x11 + |x10 x11|;       x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10 x11| ≤ x9 x11 ∧ |(2 : ℝ) * x7 x11 - x6| ≤ x6 - x12 ∧ |(2 : ℝ) * x8 x11 - x6| ≤ x6 - x12 ∧ x4 x11.val (x7 x11 + (3 / 400 : ℝ)) (x8 x11 + (3 / 400 : ℝ)) ∧ ((↑x11 : ℕ) = (13 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ (4661 / 2000 : ℝ) ≤ x8 x11 ∧ x7 x11 ≤ (47 / 25 : ℝ) ∧ (11/10 : ℝ) < x12) ∧ ((↑x11 : ℕ) = (15 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ x8 x11 ≤ (139 / 50 : ℝ)) ∧ ((↑x11 : ℕ) = (14 : ℕ) → x10 x11 ≤ (0 : ℝ))) →     (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x7 x13 - x7 x12) (x8 x13 - x8 x12) (x9 x12) (x10 x12) (x9 x13) (x10 x13)) → False)) (h1 : (let x2 (u v : ℝ) := let m := min v (1169/250-v); 143 ≤ 100*u ∧ u ≤ m ∧ 74475237 ≤ -1448175*u + 38311375*m; have x3 : ℕ := (13000 : ℕ); have x4 : ℕ → ℝ → ℝ → Prop := fun (x4 : ℕ) (x5 x6 : ℝ) =>   if x4 < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ x4;     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if x4 = (13 : ℕ) then x2 x5 x6 else if x4 = (14 : ℕ) then x2 x6 x5 else if x4 = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; have x6 : ℝ := (4661 / 1000 : ℝ); ∀ (x7 x8 x9 x10 : Fin (17 : ℕ) → ℝ),   (∀ (x11 : Fin (17 : ℕ)),       have x12 : ℝ := x9 x11 + |x10 x11|;       x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10 x11| ≤ x9 x11 ∧ |(2 : ℝ) * x7 x11 - x6| ≤ x6 - x12 ∧ |(2 : ℝ) * x8 x11 - x6| ≤ x6 - x12 ∧ x4 x11.val (x7 x11 + (3 / 400 : ℝ)) (x8 x11 + (3 / 400 : ℝ)) ∧ ((↑x11 : ℕ) = (13 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ (4661 / 2000 : ℝ) ≤ x8 x11 ∧ x7 x11 ≤ (47 / 25 : ℝ) ∧ x12 ≤ (11/10 : ℝ)) ∧ ((↑x11 : ℕ) = (15 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ x8 x11 ≤ (139 / 50 : ℝ) ∧ (11/10 : ℝ) < x12) ∧ ((↑x11 : ℕ) = (14 : ℕ) → x10 x11 ≤ (0 : ℝ))) →     (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x7 x13 - x7 x12) (x8 x13 - x8 x12) (x9 x12) (x10 x12) (x9 x13) (x10 x13)) → False)) (h2 : (let x2 (u v : ℝ) := let m := min v (1169/250-v); 143 ≤ 100*u ∧ u ≤ m ∧ 74475237 ≤ -1448175*u + 38311375*m; have x3 : ℕ := (13000 : ℕ); have x4 : ℕ → ℝ → ℝ → Prop := fun (x4 : ℕ) (x5 x6 : ℝ) =>   if x4 < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ x4;     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if x4 = (13 : ℕ) then x2 x5 x6 else if x4 = (14 : ℕ) then x2 x6 x5 else if x4 = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; have x6 : ℝ := (4661 / 1000 : ℝ); ∀ (x7 x8 x9 x10 : Fin (17 : ℕ) → ℝ),   (∀ (x11 : Fin (17 : ℕ)),       have x12 : ℝ := x9 x11 + |x10 x11|;       x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10 x11| ≤ x9 x11 ∧ |(2 : ℝ) * x7 x11 - x6| ≤ x6 - x12 ∧ |(2 : ℝ) * x8 x11 - x6| ≤ x6 - x12 ∧ x4 x11.val (x7 x11 + (3 / 400 : ℝ)) (x8 x11 + (3 / 400 : ℝ)) ∧ ((↑x11 : ℕ) = (13 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ (4661 / 2000 : ℝ) ≤ x8 x11 ∧ x7 x11 ≤ (47 / 25 : ℝ) ∧ x12 ≤ (11/10 : ℝ)) ∧ ((↑x11 : ℕ) = (15 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ x8 x11 ≤ (139 / 50 : ℝ) ∧ x12 ≤ (11/10 : ℝ)) ∧ ((↑x11 : ℕ) = (14 : ℕ) → x10 x11 ≤ (0 : ℝ)) ∧ (x11.val = 16 → (11/10 : ℝ) < x12)) →     (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x7 x13 - x7 x12) (x8 x13 - x8 x12) (x9 x12) (x10 x12) (x9 x13) (x10 x13)) → False)) : (have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ := (13000 : ℕ); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ);     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; have x6 : ℝ := (4661 / 1000 : ℝ); ∀ (x7 x8 x9 x10 : Fin (17 : ℕ) → ℝ),   (∀ (x11 : Fin (17 : ℕ)),       have x12 : ℝ := x9 x11 + |x10 x11|;       x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10 x11| ≤ x9 x11 ∧ |(2 : ℝ) * x7 x11 - x6| ≤ x6 - x12 ∧ |(2 : ℝ) * x8 x11 - x6| ≤ x6 - x12 ∧ x4 x11 (x7 x11 + (3 / 400 : ℝ)) (x8 x11 + (3 / 400 : ℝ)) ∧ ((↑x11 : ℕ) = (13 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ (4661 / 2000 : ℝ) ≤ x8 x11 ∧ x7 x11 ≤ (47 / 25 : ℝ)) ∧ ((↑x11 : ℕ) = (15 : ℕ) → (0 : ℝ) ≤ x10 x11 ∧ x8 x11 ≤ (139 / 50 : ℝ)) ∧ ((↑x11 : ℕ) = (14 : ℕ) → x10 x11 ≤ (0 : ℝ))) →     (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x7 x13 - x7 x12) (x8 x13 - x8 x12) (x9 x12) (x10 x12) (x9 x13) (x10 x13)) → False) := by
  intro sector wedge base cell sep side X Y a b hw hp
  have unit_l1_lower (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
      1 ≤ |u| + |v| := by
    by_contra! hlt
    have hp := mul_pos (sub_pos.mpr hlt) (show 0 < 1 + |u| + |v| by positivity)
    nlinarith [sq_abs u, sq_abs v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]

  have projection_box {a b dx dy A B X Y : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
      (hx : |dx| ≤ X) (hy : |dy| ≤ Y) : |a*dx+b*dy| ≤ A*X+B*Y := by
    calc
      _ ≤ |a*dx| + |b*dy| := abs_add_le .. 
      _ = |a| * |dx| + |b| * |dy| := by rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add (mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb))
  have hu (i : Fin 17) : a i ^ 2 + b i ^ 2 = 1 := (hw i).1
  have coreTilt : 11/10 < |a 13| + |b 13| ∨ 11/10 < |a 15| + |b 15| ∨
      11/10 < |a 16| + |b 16| := by
    let core (k : Fin 17) := k = 13 ∨ k = 15 ∨ k = 16
    have bounds (k : Fin 17) (hk : core k) :
        569/400 ≤ X k ∧ X k ≤ 6477/2000 ∧ 19/10 ≤ Y k ∧ Y k ≤ 14/5 := by
      have hc := (hw k).2.2.2.2.1
      rcases hk with rfl | rfl | rfl
      all_goals
        norm_num [cell,sector,wedge] at hc
        rcases hc with ⟨h1,⟨h2,h3⟩,h4,h5⟩
      · have hpos := (hw 13).2.2.2.2.2.1 rfl
        refine ⟨?_,?_,?_,?_⟩ <;> linarith [hpos.2.1,hpos.2.2]
      · have hpos := (hw 15).2.2.2.2.2.2.1 rfl
        refine ⟨?_,?_,?_,?_⟩ <;> linarith [hpos.2]
      · refine ⟨?_,?_,?_,?_⟩ <;> linarith
    by_contra! hs
    have cap (k : Fin 17) (hk : core k) : |a k| + |b k| ≤ 11/10 := by
      rcases hk with rfl | rfl | rfl
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2
    have apart (k l : Fin 17) (hk : core k) (hl : core l) (hne : k ≠ l) :
        909/1000 < |X l-X k| := by
      by_contra! hdx
      have bk := bounds k hk
      have bl := bounds l hl
      have hdy : |Y l-Y k| ≤ 909/1000 := abs_le.mpr ⟨by linarith [bk.2.2,bl.2.2],by linarith [bk.2.2,bl.2.2]⟩
      have narrow {u v : ℝ} (h : |u| + |v| ≤ 11/10) : |u*(X l-X k)+v*(Y l-Y k)| < 1 := by
        have hproj := projection_box (le_refl |u|) (le_refl |v|) hdx hdy
        linarith
      have rel : (a k*a l+b k*b l)^2+(a k*b l-b k*a l)^2=1 := by
        calc
          _ = (a k^2+b k^2)*(a l^2+b l^2) := by ring
          _ = _ := by rw [hu,hu]; norm_num
      have rad := unit_l1_lower _ _ rel
      have hh := hp k l hne
      dsimp only [sep] at hh
      rcases hh with h|h|h|h
      · linarith [narrow (cap k hk)]
      · linarith [narrow (by simpa [add_comm] using cap k hk : |-b k| + |a k| ≤ 11/10)]
      · linarith [narrow (cap l hl)]
      · linarith [narrow (by simpa [add_comm] using cap l hl : |-b l| + |a l| ≤ 11/10)]
    have h13 : core 13 := Or.inl rfl
    have h15 : core 15 := Or.inr (Or.inl rfl)
    have h16 : core 16 := Or.inr (Or.inr rfl)
    have p := lt_abs.mp (apart 13 15 h13 h15 (by decide))
    have q := lt_abs.mp (apart 15 16 h15 h16 (by decide))
    have r := lt_abs.mp (apart 13 16 h13 h16 (by decide))
    have s := bounds 13 h13
    have t := bounds 15 h15
    have u := bounds 16 h16
    rcases p with p|p <;> rcases q with q|q <;> rcases r with r|r <;>
      linarith [s.1,s.2.1,t.1,t.2.1,u.1,u.2.1]

  let cw (u v : ℝ) := let m := min v (1169/250-v); 143 ≤ 100*u ∧ u ≤ m ∧ 74475237 ≤ -1448175*u+38311375*m
  have compact (u v : ℝ) (h : wedge u v) : cw u v := by
    obtain ⟨h1,⟨h2,h3⟩,h4,h5⟩ := h
    unfold cw
    rcases le_total v (1169/250-v) with H | H
    · simpa only [min_eq_left H] using And.intro h1 (And.intro h2 h3)
    · simpa only [min_eq_right H] using And.intro h1 (And.intro h4 h5)
  let cc : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (base ^ (4 : ℕ)) ^ (↑x4 : ℕ);     (↑(x7 % base) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / base % base) : ℝ) ∧ (↑(x7 / base ^ (2 : ℕ) % base) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / base ^ (3 : ℕ) % base) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then cw x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then cw x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then cw ((1169 / 250 : ℝ) - x6) x5 else cw ((1169 / 250 : ℝ) - x5) x6
  have boxes (i : Fin 17) : cc i (X i+3/400) (Y i+3/400) := by
    have h := (hw i).2.2.2.2.1
    dsimp only [cc,cell] at h ⊢
    split_ifs at h ⊢ <;> first | exact h | exact compact _ _ h
  have rad (i : Fin 17) : |a i| = a i := abs_of_nonneg ((abs_nonneg _).trans (hw i).2.1)
  simp only [rad] at coreTilt
  by_cases t13 : 11/10 < a 13 + |b 13|
  · apply h0 X Y a b _ hp
    intro i
    obtain ⟨hA,hB,hX,hY,_,u,v,w⟩ := hw i
    refine ⟨hA,hB,hX,hY,boxes i,?_,v,w⟩
    intro hi
    obtain ⟨p,q,t⟩ := u hi
    obtain rfl : i = 13 := Fin.ext hi
    exact ⟨p,q,t,t13⟩
  by_cases t15 : 11/10 < a 15 + |b 15|
  · apply h1 X Y a b _ hp
    intro i
    obtain ⟨hA,hB,hX,hY,_,u,v,w⟩ := hw i
    refine ⟨hA,hB,hX,hY,boxes i,?_,?_,w⟩
    · intro hi
      obtain ⟨p,q,t⟩ := u hi
      obtain rfl : i = 13 := Fin.ext hi
      exact ⟨p,q,t,le_of_not_gt t13⟩
    · intro hi
      obtain ⟨p,q⟩ := v hi
      obtain rfl : i = 15 := Fin.ext hi
      exact ⟨p,q,t15⟩
  apply h2 X Y a b _ hp
  intro i
  obtain ⟨hA,hB,hX,hY,_,u,v,w⟩ := hw i
  refine ⟨hA,hB,hX,hY,boxes i,?_,?_,w,?_⟩
  · intro hi
    obtain ⟨p,q,t⟩ := u hi
    obtain rfl : i = 13 := Fin.ext hi
    exact ⟨p,q,t,le_of_not_gt t13⟩
  · intro hi
    obtain ⟨p,q⟩ := v hi
    obtain rfl : i = 15 := Fin.ext hi
    exact ⟨p,q,le_of_not_gt t15⟩
  · intro hi
    obtain rfl : i = 16 := Fin.ext hi
    exact (coreTilt.resolve_left t13).resolve_left t15
