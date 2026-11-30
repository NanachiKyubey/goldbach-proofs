import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 排除 T1528 占格分支 0（第 13 块半角非正且中心位于下半区）。
-- child 1 en: Exclude T1528 occupancy branch 0 (square 13 nonpositive sine and lower half-plane center).
-- child 2 zh: 排除 T1528 占格分支 1（第 13 块半角非正且中心位于上半区）。
-- child 2 en: Exclude T1528 occupancy branch 1 (square 13 nonpositive sine and upper half-plane center).
-- child 3 zh: 排除 T1528 占格分支 2（第 13 块半角非负且中心位于下半区）。
-- child 3 en: Exclude T1528 occupancy branch 2 (square 13 nonnegative sine and lower half-plane center).
-- child 4 zh: 排除 T1528 占格分支 3（第 13 块半角非负且中心位于上半区）。
-- child 4 en: Exclude T1528 occupancy branch 3 (square 13 nonnegative sine and upper half-plane center).

theorem Conjectures.Cuts.Cut8a4010fbc0f1f06f3fd54268
    (hB0 : let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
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
  let fit1 : ℝ → ℝ → Prop := fun (w z : ℝ) =>
    w ≤ (2 : ℝ) * z ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - z);
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      fit1 w (x i) ∧ fit1 w (y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ)) ∧
      (Fin.val i = (13 : ℕ) → v i ≤ (0 : ℝ) ∧ y i ≤ (4661 / 2000 : ℝ))) → False)
    (hB1 : let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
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
  let fit1 : ℝ → ℝ → Prop := fun (w z : ℝ) =>
    w ≤ (2 : ℝ) * z ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - z);
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      fit1 w (x i) ∧ fit1 w (y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ)) ∧
      (Fin.val i = (13 : ℕ) → v i ≤ (0 : ℝ) ∧ (4661 / 2000 : ℝ) ≤ y i)) → False)
    (hB2 : let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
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
  let fit1 : ℝ → ℝ → Prop := fun (w z : ℝ) =>
    w ≤ (2 : ℝ) * z ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - z);
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      fit1 w (x i) ∧ fit1 w (y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ)) ∧
      (Fin.val i = (13 : ℕ) → (0 : ℝ) ≤ v i ∧ y i ≤ (4661 / 2000 : ℝ))) → False)
    (hB3 : let hP : ℝ → ℝ → Prop := fun (X Y : ℝ) =>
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
  let fit1 : ℝ → ℝ → Prop := fun (w z : ℝ) =>
    w ≤ (2 : ℝ) * z ∧ w ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - z);
  ∀ (x y u v : Fin (17 : ℕ) → ℝ),
    (∀ (i : Fin (17 : ℕ)),
      let w : ℝ := u i + |v i|;
      u i ^ (2 : ℕ) + v i ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ u i ∧ |v i| ≤ u i ∧
      fit1 w (x i) ∧ fit1 w (y i)) →
    (∀ (i j : Fin (17 : ℕ)), i ≠ j → sep4 (x j - x i) (y j - y i) (u i) (v i) (u j) (v j)) →
    (∀ (i : Fin (17 : ℕ)), inCell i (x i + (3 / 400 : ℝ)) (y i + (3 / 400 : ℝ)) ∧
      (Fin.val i = (13 : ℕ) → (0 : ℝ) ≤ v i ∧ (4661 / 2000 : ℝ) ≤ y i)) → False) :
    (have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x3 - (13000 : ℕ) * (x3 / (13000 : ℕ)); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (28561000000000000 : ℕ) ^ (↑x4 : ℕ);     (↑(x3 x7) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x3 (x7 / (13000 : ℕ))) : ℝ) ∧ (↑(x3 (x7 / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x3 (x7 / (2197000000000 : ℕ))) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),   (∀ (x10 : Fin (17 : ℕ)),       have x11 : ℝ := x8 x10 + |x9 x10|;       x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ (0 : ℝ) ≤ x8 x10 ∧ |x9 x10| ≤ x8 x10 ∧ x11 ≤ (2 : ℝ) * x6 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x11 ≤ (2 : ℝ) * x7 x10 ∧ x11 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10)) →     (∀ (x11 x12 : Fin (17 : ℕ)), x11 ≠ x12 → x5 (x6 x12 - x6 x11) (x7 x12 - x7 x11) (x8 x11) (x9 x11) (x8 x12) (x9 x12)) → (∀ (x12 : Fin (17 : ℕ)), x4 x12 (x6 x12 + (3 / 400 : ℝ)) (x7 x12 + (3 / 400 : ℝ))) → False) := by
  classical
  dsimp only at hB0 hB1 hB2 hB3 ⊢
  intro x y u v hfit hsep hocc
  have hfit' : ∀ i : Fin 17,
      u i ^ 2 + v i ^ 2 = 1 ∧ 0 ≤ u i ∧ |v i| ≤ u i ∧
      ((u i + |v i| ≤ 2 * x i ∧ u i + |v i| ≤ 2 * (4661 / 1000 - x i)) ∧
       (u i + |v i| ≤ 2 * y i ∧ u i + |v i| ≤ 2 * (4661 / 1000 - y i))) := by
    intro i
    obtain ⟨h1, h2, h3, hx1, hx2, hy1, hy2⟩ := hfit i
    exact ⟨h1, h2, h3, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  let i13 : Fin 17 := ⟨13, by decide⟩
  have eq13 : ∀ i : Fin 17, Fin.val i = 13 → i = i13 := fun i hi => Fin.ext hi
  rcases le_total (v i13) 0 with hv | hv
  · rcases le_total (y i13) (4661 / 2000) with hy | hy
    · exact hB0 x y u v hfit' hsep (fun i => ⟨hocc i, fun hi => by rw [eq13 i hi]; exact ⟨hv, hy⟩⟩)
    · exact hB1 x y u v hfit' hsep (fun i => ⟨hocc i, fun hi => by rw [eq13 i hi]; exact ⟨hv, hy⟩⟩)
  · rcases le_total (y i13) (4661 / 2000) with hy | hy
    · exact hB2 x y u v hfit' hsep (fun i => ⟨hocc i, fun hi => by rw [eq13 i hi]; exact ⟨hv, hy⟩⟩)
    · exact hB3 x y u v hfit' hsep (fun i => ⟨hocc i, fun hi => by rw [eq13 i hi]; exact ⟨hv, hy⟩⟩)
