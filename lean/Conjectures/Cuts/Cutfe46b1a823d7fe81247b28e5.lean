import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 将任意 17 个内部不交的单位正方形装填归一化为主扇区朝向并导出精确四轴投影分离不等式。
-- child 1 en: Normalize any 17 interior-disjoint unit squares to canonical quarter-turn orientations with exact four-axis separation.
-- child 2 zh: 在边长 4.661 下排除中心落入 T1528 代表占格多边形的 17 个单位正方形配置。
-- child 2 en: Exclude 17 unit squares at side 4.661 whose centers occupy the T1528 representative cell polygons.
-- child 3 zh: 在边长 4.661 且存在旋转幅度超过 1.09 时排除非 T1528 占格配置。
-- child 3 en: Exclude tilted 17-square configurations at side 4.661 outside the T1528 cell occupancy assignment.

theorem Conjectures.Cuts.Cutfe46b1a823d7fe81247b28e5
    (hCanon : let inside : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x y a b X Y : ℝ) =>
    |a * (X - x) + b * (Y - y)| < (1 / 2 : ℝ) ∧ |-b * (X - x) + a * (Y - y)| < (1 / 2 : ℝ);
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  ∀ (x y a b : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)), a i ^ (2 : ℕ) + b i ^ (2 : ℕ) = (1 : ℝ)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → ∀ (X Y : ℝ),
      inside (x i) (y i) (a i) (b i) X Y → ¬inside (x j) (y j) (a j) (b j) X Y) →
    ∃ (u v : Fin (17 : ℕ) → ℝ),
      (∀ (i : Fin (17 : ℕ)), u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧
        (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧ u i + |v i| = |a i| + |b i|) ∧
      (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)))
    (hT1528 : let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    X ≤ Y ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * X + (38311375 : ℝ) * Y;
  let inP5 : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    (143 : ℝ) ≤ (100 : ℝ) * X ∧ hP X Y ∧ hP X ((1169 / 250 : ℝ) - Y);
  let rem : ℕ → ℕ := fun (n : ℕ) => n - (13000 : ℕ) * (n / (13000 : ℕ));
  let inCell : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (i : Fin (17 : ℕ)) (X Y : ℝ) =>
    if Fin.val i < (13 : ℕ) then
      let c : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / ((28561000000000000 : ℕ) ^ Fin.val i);
      (Nat.cast (rem c) : ℝ) ≤ (3000 : ℝ) * X ∧
      (3000 : ℝ) * X ≤ (Nat.cast (rem (c / (13000 : ℕ))) : ℝ) ∧
      (Nat.cast (rem (c / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * Y ∧
      (3000 : ℝ) * Y ≤ (Nat.cast (rem (c / (2197000000000 : ℕ))) : ℝ)
    else if Fin.val i = (13 : ℕ) then inP5 X Y
    else if Fin.val i = (14 : ℕ) then inP5 Y X
    else if Fin.val i = (15 : ℕ) then inP5 ((1169 / 250 : ℝ) - Y) X
    else inP5 ((1169 / 250 : ℝ) - X) Y;
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      w ≤ (2 : ℝ) * x i ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
      w ≤ (2 : ℝ) * y i ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ))) → False)
    (hOther : let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    X ≤ Y ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * X + (38311375 : ℝ) * Y;
  let inP5 : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    (143 : ℝ) ≤ (100 : ℝ) * X ∧ hP X Y ∧ hP X ((1169 / 250 : ℝ) - Y);
  let rem : ℕ → ℕ := fun (n : ℕ) => n - (13000 : ℕ) * (n / (13000 : ℕ));
  let inCell : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (i : Fin (17 : ℕ)) (X Y : ℝ) =>
    if Fin.val i < (13 : ℕ) then
      let c : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / ((28561000000000000 : ℕ) ^ Fin.val i);
      (Nat.cast (rem c) : ℝ) ≤ (3000 : ℝ) * X ∧
      (3000 : ℝ) * X ≤ (Nat.cast (rem (c / (13000 : ℕ))) : ℝ) ∧
      (Nat.cast (rem (c / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * Y ∧
      (3000 : ℝ) * Y ≤ (Nat.cast (rem (c / (2197000000000 : ℕ))) : ℝ)
    else if Fin.val i = (13 : ℕ) then inP5 X Y
    else if Fin.val i = (14 : ℕ) then inP5 Y X
    else if Fin.val i = (15 : ℕ) then inP5 ((1169 / 250 : ℝ) - Y) X
    else inP5 ((1169 / 250 : ℝ) - X) Y;
  let sep4 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (dx dy a b c d : ℝ) =>
    let g : ℝ := ((1 : ℝ) + |a * c + b * d| + |a * d - b * c|) / (2 : ℝ);
    g ≤ |a * dx + b * dy| ∨ g ≤ |-b * dx + a * dy| ∨
    g ≤ |c * dx + d * dy| ∨ g ≤ |-d * dx + c * dy|;
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      w ≤ (2 : ℝ) * x i ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x i) ∧
      w ≤ (2 : ℝ) * y i ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∃ (i : Fin (17 : ℕ)), (109 / 100 : ℝ) < u i + |v i|) →
    ¬(∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ))) → False) :
    (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) → (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 → ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) → (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8|) → False) := by
  classical
  dsimp only at hCanon hT1528 hOther ⊢
  intro x y a b hfit hdis htilted
  obtain ⟨u, v, huv, hsep⟩ := hCanon x y a b (fun i => (hfit i).1) hdis
  have hfit' : ∀ i : Fin 17,
      u i ^ 2 + v i ^ 2 = 1 ∧ 0 ≤ u i ∧ |v i| ≤ u i ∧
      u i + |v i| ≤ 2 * x i ∧ u i + |v i| ≤ 2 * (4661 / 1000 - x i) ∧
      u i + |v i| ≤ 2 * y i ∧ u i + |v i| ≤ 2 * (4661 / 1000 - y i) := by
    intro i
    obtain ⟨hu1, hu2, hu3, hw⟩ := huv i
    obtain ⟨_, hx1, hx2, hy1, hy2⟩ := hfit i
    rw [← hw] at hx1 hx2 hy1 hy2
    exact ⟨hu1, hu2, hu3, hx1, hx2, hy1, hy2⟩
  obtain ⟨i0, hi0⟩ := htilted
  have htilted' : ∃ i : Fin 17, (109 / 100 : ℝ) < u i + |v i| := by
    refine ⟨i0, ?_⟩
    rw [(huv i0).2.2.2]
    exact hi0
  let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    X ≤ Y ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * X + (38311375 : ℝ) * Y
  let inP5 : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
    (143 : ℝ) ≤ (100 : ℝ) * X ∧ hP X Y ∧ hP X ((1169 / 250 : ℝ) - Y)
  let rem : ℕ → ℕ := fun (n : ℕ) => n - (13000 : ℕ) * (n / (13000 : ℕ))
  let inCell : Fin 17 → ℝ → ℝ → Prop := fun i X Y =>
    if Fin.val i < 13 then
      let c : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / ((28561000000000000 : ℕ) ^ Fin.val i)
      (Nat.cast (rem c) : ℝ) ≤ 3000 * X ∧
      3000 * X ≤ (Nat.cast (rem (c / 13000)) : ℝ) ∧
      (Nat.cast (rem (c / 169000000)) : ℝ) ≤ 3000 * Y ∧
      3000 * Y ≤ (Nat.cast (rem (c / 2197000000000)) : ℝ)
    else if Fin.val i = 13 then inP5 X Y
    else if Fin.val i = 14 then inP5 Y X
    else if Fin.val i = 15 then inP5 (1169 / 250 - Y) X
    else inP5 (1169 / 250 - X) Y
  by_cases hocc : ∀ i : Fin 17, inCell i (x i + 3 / 400) (y i + 3 / 400)
  · exact hT1528 x y u v hfit' hsep hocc
  · exact hOther x y u v hfit' hsep htilted' hocc
