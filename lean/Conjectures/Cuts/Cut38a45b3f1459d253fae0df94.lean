import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 排除 T1528 占格分支 0.1.0（第 13 块正弦非正、中心位于下半区且横坐标不超过 46/25，第 14 块正弦非负且纵坐标不超过 46/25）。
-- child 1 en: Exclude T1528 occupancy branch 0.1.0 (square 13 nonpositive sine, lower half-plane, x at most 46/25; square 14 nonnegative sine, y at most 46/25).
-- child 2 zh: 排除 T1528 占格分支 0.1.1（第 13 块正弦非正、中心位于下半区且横坐标不超过 46/25，第 14 块正弦非负且纵坐标不低于 46/25）。
-- child 2 en: Exclude T1528 occupancy branch 0.1.1 (square 13 nonpositive sine, lower half-plane, x at most 46/25; square 14 nonnegative sine, y at least 46/25).
-- child 3 zh: 排除 T1528 占格分支 0.1.2（第 13 块正弦非正、中心位于下半区且横坐标不低于 46/25，第 14 块正弦非负且纵坐标不超过 46/25）。
-- child 3 en: Exclude T1528 occupancy branch 0.1.2 (square 13 nonpositive sine, lower half-plane, x at least 46/25; square 14 nonnegative sine, y at most 46/25).

theorem Conjectures.Cuts.Cut38a45b3f1459d253fae0df94
    (h₁ : have x1 : ℝ → ℝ → Prop := fun a b => a ≤ b ∧ (74475237 : ℝ) ≤ -1448175 * a + 38311375 * b; have x2 : ℝ → ℝ → Prop := fun a b => 143 ≤ 100 * a ∧ x1 a b ∧ x1 a (1169 / 250 - b); have m : ℕ := 13000; have x4 : Fin 17 → ℝ → ℝ → Prop := fun k u v => if (k : ℕ) < 13 then have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (m ^ 4) ^ (k : ℕ); ((w % m : ℕ) : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (((w / m) % m : ℕ) : ℝ) ∧ (((w / m ^ 2) % m : ℕ) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (((w / m ^ 3) % m : ℕ) : ℝ) else if (k : ℕ) = 13 then x2 u v else if (k : ℕ) = 14 then x2 v u else if (k : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a1 b1 a2 b2 => have g : ℝ := (1 + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2; g ≤ |a1 * dx + b1 * dy| ∨ g ≤ |-b1 * dx + a1 * dy| ∨ g ≤ |a2 * dx + b2 * dy| ∨ g ≤ |-b2 * dx + a2 * dy|; ∀ (x y a b : Fin 17 → ℝ), (∀ k : Fin 17, a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧ a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧ a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧ x4 k (x k + 3 / 400) (y k + 3 / 400)) → b 13 ≤ 0 ∧ y 13 ≤ 4661 / 2000 ∧ x 13 ≤ 46 / 25 ∧ 0 ≤ b 14 ∧ y 14 ≤ 46 / 25 → (∀ i j : Fin 17, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False)
    (h₂ : have x1 : ℝ → ℝ → Prop := fun a b => a ≤ b ∧ (74475237 : ℝ) ≤ -1448175 * a + 38311375 * b; have x2 : ℝ → ℝ → Prop := fun a b => 143 ≤ 100 * a ∧ x1 a b ∧ x1 a (1169 / 250 - b); have m : ℕ := 13000; have x4 : Fin 17 → ℝ → ℝ → Prop := fun k u v => if (k : ℕ) < 13 then have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (m ^ 4) ^ (k : ℕ); ((w % m : ℕ) : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (((w / m) % m : ℕ) : ℝ) ∧ (((w / m ^ 2) % m : ℕ) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (((w / m ^ 3) % m : ℕ) : ℝ) else if (k : ℕ) = 13 then x2 u v else if (k : ℕ) = 14 then x2 v u else if (k : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a1 b1 a2 b2 => have g : ℝ := (1 + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2; g ≤ |a1 * dx + b1 * dy| ∨ g ≤ |-b1 * dx + a1 * dy| ∨ g ≤ |a2 * dx + b2 * dy| ∨ g ≤ |-b2 * dx + a2 * dy|; ∀ (x y a b : Fin 17 → ℝ), (∀ k : Fin 17, a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧ a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧ a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧ x4 k (x k + 3 / 400) (y k + 3 / 400)) → b 13 ≤ 0 ∧ y 13 ≤ 4661 / 2000 ∧ x 13 ≤ 46 / 25 ∧ 0 ≤ b 14 ∧ 46 / 25 ≤ y 14 → (∀ i j : Fin 17, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False)
    (h₃ : have x1 : ℝ → ℝ → Prop := fun a b => a ≤ b ∧ (74475237 : ℝ) ≤ -1448175 * a + 38311375 * b; have x2 : ℝ → ℝ → Prop := fun a b => 143 ≤ 100 * a ∧ x1 a b ∧ x1 a (1169 / 250 - b); have m : ℕ := 13000; have x4 : Fin 17 → ℝ → ℝ → Prop := fun k u v => if (k : ℕ) < 13 then have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (m ^ 4) ^ (k : ℕ); ((w % m : ℕ) : ℝ) ≤ 3000 * u ∧ 3000 * u ≤ (((w / m) % m : ℕ) : ℝ) ∧ (((w / m ^ 2) % m : ℕ) : ℝ) ≤ 3000 * v ∧ 3000 * v ≤ (((w / m ^ 3) % m : ℕ) : ℝ) else if (k : ℕ) = 13 then x2 u v else if (k : ℕ) = 14 then x2 v u else if (k : ℕ) = 15 then x2 (1169 / 250 - v) u else x2 (1169 / 250 - u) v; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun dx dy a1 b1 a2 b2 => have g : ℝ := (1 + |a1 * a2 + b1 * b2| + |a1 * b2 - b1 * a2|) / 2; g ≤ |a1 * dx + b1 * dy| ∨ g ≤ |-b1 * dx + a1 * dy| ∨ g ≤ |a2 * dx + b2 * dy| ∨ g ≤ |-b2 * dx + a2 * dy|; ∀ (x y a b : Fin 17 → ℝ), (∀ k : Fin 17, a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧ a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧ a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧ x4 k (x k + 3 / 400) (y k + 3 / 400)) → b 13 ≤ 0 ∧ y 13 ≤ 4661 / 2000 ∧ 46 / 25 ≤ x 13 ∧ 0 ≤ b 14 ∧ y 14 ≤ 46 / 25 → (∀ i j : Fin 17, i ≠ j → x5 (x j - x i) (y j - y i) (a i) (b i) (a j) (b j)) → False) :
    (have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => x3 - (13000 : ℕ) * (x3 / (13000 : ℕ)); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) => if (↑x4 : ℕ) < (13 : ℕ) then have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (28561000000000000 : ℕ) ^ (↑x4 : ℕ); (↑(x3 x7) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x3 (x7 / (13000 : ℕ))) : ℝ) ∧ (↑(x3 (x7 / (169000000 : ℕ))) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x3 (x7 / (2197000000000 : ℕ))) : ℝ) else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) => have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ); x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; have x6 : ℝ → ℝ → Prop := fun (x6 x7 : ℝ) => x6 ≤ (2 : ℝ) * x7 ∧ x6 ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7); ∀ (x7 x8 x9 x10 : Fin (17 : ℕ) → ℝ), (∀ (x11 : Fin (17 : ℕ)), have x12 : ℝ := x9 x11 + |x10 x11|; x9 x11 ^ (2 : ℕ) + x10 x11 ^ (2 : ℕ) = (1 : ℝ) ∧ |x10 x11| ≤ x9 x11 ∧ x6 x12 (x7 x11) ∧ x6 x12 (x8 x11) ∧ x4 x11 (x7 x11 + (3 / 400 : ℝ)) (x8 x11 + (3 / 400 : ℝ)) ∧ ((↑x11 : ℕ) = (13 : ℕ) → x10 x11 ≤ (0 : ℝ) ∧ x8 x11 ≤ (4661 / 2000 : ℝ)) ∧ ((↑x11 : ℕ) = (14 : ℕ) → (0 : ℝ) ≤ x10 x11)) → (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x7 x13 - x7 x12) (x8 x13 - x8 x12) (x9 x12) (x10 x12) (x9 x13) (x10 x13)) → False) := by
  dsimp only
  intro x y a b hbox hsep
  have hmod : ∀ n : ℕ, n - 13000 * (n / 13000) = Nat.mod n 13000 := fun n => by
    have h := Nat.div_add_mod n 13000
    change 13000 * (n / 13000) + Nat.mod n 13000 = n at h
    omega
  have hbox' : ∀ k : Fin 17,
      a k ^ 2 + b k ^ 2 = 1 ∧ |b k| ≤ a k ∧
      a k + |b k| ≤ 2 * x k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - x k) ∧
      a k + |b k| ≤ 2 * y k ∧ a k + |b k| ≤ 2 * (4661 / 1000 - y k) ∧
      (if (↑k : ℕ) < 13 then
        have w : ℕ := 6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 / (13000 ^ 4) ^ (↑k : ℕ)
        ((Nat.mod w 13000 : ℕ) : ℝ) ≤ 3000 * (x k + 3 / 400) ∧
        3000 * (x k + 3 / 400) ≤ (((Nat.mod (w / 13000) 13000) : ℕ) : ℝ) ∧
        (((Nat.mod (w / 13000 ^ 2) 13000) : ℕ) : ℝ) ≤ 3000 * (y k + 3 / 400) ∧
        3000 * (y k + 3 / 400) ≤ (((Nat.mod (w / 13000 ^ 3) 13000) : ℕ) : ℝ)
      else if (↑k : ℕ) = 13 then
        143 ≤ 100 * (x k + 3 / 400) ∧ (x k + 3 / 400 ≤ y k + 3 / 400 ∧ 74475237 ≤ -1448175 * (x k + 3 / 400) + 38311375 * (y k + 3 / 400)) ∧ (x k + 3 / 400 ≤ 1169 / 250 - (y k + 3 / 400) ∧ 74475237 ≤ -1448175 * (x k + 3 / 400) + 38311375 * (1169 / 250 - (y k + 3 / 400)))
      else if (↑k : ℕ) = 14 then
        143 ≤ 100 * (y k + 3 / 400) ∧ (y k + 3 / 400 ≤ x k + 3 / 400 ∧ 74475237 ≤ -1448175 * (y k + 3 / 400) + 38311375 * (x k + 3 / 400)) ∧ (y k + 3 / 400 ≤ 1169 / 250 - (x k + 3 / 400) ∧ 74475237 ≤ -1448175 * (y k + 3 / 400) + 38311375 * (1169 / 250 - (x k + 3 / 400)))
      else if (↑k : ℕ) = 15 then
        143 ≤ 100 * (1169 / 250 - (y k + 3 / 400)) ∧ (1169 / 250 - (y k + 3 / 400) ≤ x k + 3 / 400 ∧ 74475237 ≤ -1448175 * (1169 / 250 - (y k + 3 / 400)) + 38311375 * (x k + 3 / 400)) ∧ (1169 / 250 - (y k + 3 / 400) ≤ 1169 / 250 - (x k + 3 / 400) ∧ 74475237 ≤ -1448175 * (1169 / 250 - (y k + 3 / 400)) + 38311375 * (1169 / 250 - (x k + 3 / 400)))
      else
        143 ≤ 100 * (1169 / 250 - (x k + 3 / 400)) ∧ (1169 / 250 - (x k + 3 / 400) ≤ y k + 3 / 400 ∧ 74475237 ≤ -1448175 * (1169 / 250 - (x k + 3 / 400)) + 38311375 * (y k + 3 / 400)) ∧ (1169 / 250 - (x k + 3 / 400) ≤ 1169 / 250 - (y k + 3 / 400) ∧ 74475237 ≤ -1448175 * (1169 / 250 - (x k + 3 / 400)) + 38311375 * (1169 / 250 - (y k + 3 / 400)))) := by
    intro k
    rcases hbox k with ⟨hk1, hk2, ⟨hk3a, hk3b⟩, ⟨hk4a, hk4b⟩, hk5, _, _⟩
    refine ⟨hk1, hk2, hk3a, hk3b, hk4a, hk4b, ?_⟩
    by_cases hlt : (↑k : ℕ) < 13
    · simp only [hlt, ↓reduceIte] at hk5 ⊢
      have h2 : (13000 : ℕ) ^ 2 = 169000000 := rfl
      have h3 : (13000 : ℕ) ^ 3 = 2197000000000 := rfl
      have h4 : (13000 : ℕ) ^ 4 = 28561000000000000 := rfl
      simpa only [hmod, h2, h3, h4] using hk5
    · simpa only [hlt, ↓reduceIte] using hk5
  have hb13 : b 13 ≤ (0 : ℝ) := ((hbox 13).2.2.2.2.2.1 rfl).1
  have hy13_hi : y 13 ≤ (4661 / 2000 : ℝ) := ((hbox 13).2.2.2.2.2.1 rfl).2
  have hb14 : (0 : ℝ) ≤ b 14 := (hbox 14).2.2.2.2.2.2 rfl
  rcases le_total (x 13) (46 / 25 : ℝ) with hx13 | hx13
  · rcases le_total (y 14) (46 / 25 : ℝ) with hy14 | hy14
    · exact h₁ x y a b hbox' ⟨hb13, hy13_hi, hx13, hb14, hy14⟩ hsep
    · exact h₂ x y a b hbox' ⟨hb13, hy13_hi, hx13, hb14, hy14⟩ hsep
  · rcases le_total (y 14) (46 / 25 : ℝ) with hy14 | hy14
    · exact h₃ x y a b hbox' ⟨hb13, hy13_hi, hx13, hb14, hy14⟩ hsep
    · have h13 := hbox (13 : Fin 17)
      have h14 := hbox (14 : Fin 17)
      have hne : (13 : Fin 17) ≠ (14 : Fin 17) := by decide
      have hsep1314 := hsep (13 : Fin 17) (14 : Fin 17) hne
      have hdist : 1 ≤ (x 14 - x 13) ^ 2 + (y 14 - y 13) ^ 2 := by
        have hrot : (a 13 * a 14 + b 13 * b 14) ^ 2 + (a 13 * b 14 - b 13 * a 14) ^ 2 = 1 := by
          nlinarith only [h13.1, h14.1]
        have hl1 : 1 ≤ |a 13 * a 14 + b 13 * b 14| + |a 13 * b 14 - b 13 * a 14| := by
          have hp := abs_nonneg (a 13 * a 14 + b 13 * b 14)
          have hq := abs_nonneg (a 13 * b 14 - b 13 * a 14)
          have hsq : (|a 13 * a 14 + b 13 * b 14| + |a 13 * b 14 - b 13 * a 14|) ^ 2 =
              (a 13 * a 14 + b 13 * b 14) ^ 2 + (a 13 * b 14 - b 13 * a 14) ^ 2 +
              2 * |a 13 * a 14 + b 13 * b 14| * |a 13 * b 14 - b 13 * a 14| := by
            rw [add_sq, sq_abs, sq_abs]
            ring
          nlinarith only [hrot, hsq, hp, hq, mul_nonneg hp hq]
        have hg : (1 : ℝ) ≤ ((1 : ℝ) + |a 13 * a 14 + b 13 * b 14| + |a 13 * b 14 - b 13 * a 14|) / (2 : ℝ) := by
          linarith only [hl1]
        have hproj (u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) (h1 : 1 ≤ |u * (x 14 - x 13) + v * (y 14 - y 13)|) :
            1 ≤ (x 14 - x 13) ^ 2 + (y 14 - y 13) ^ 2 := by
          have hsq : 1 ≤ (u * (x 14 - x 13) + v * (y 14 - y 13)) ^ 2 := by
            have habs := sq_abs (u * (x 14 - x 13) + v * (y 14 - y 13))
            nlinarith only [h1, habs, abs_nonneg (u * (x 14 - x 13) + v * (y 14 - y 13))]
          have hcs : (u * (x 14 - x 13) + v * (y 14 - y 13)) ^ 2 ≤
              (u ^ 2 + v ^ 2) * ((x 14 - x 13) ^ 2 + (y 14 - y 13) ^ 2) := by
            nlinarith only [sq_nonneg (u * (y 14 - y 13) - v * (x 14 - x 13))]
          rw [huv, one_mul] at hcs
          linarith only [hsq, hcs]
        rcases hsep1314 with h0 | h1 | h2 | h3
        · exact hproj (a 13) (b 13) h13.1 (hg.trans h0)
        · exact hproj (-b 13) (a 13) (by nlinarith only [h13.1]) (hg.trans h1)
        · exact hproj (a 14) (b 14) h14.1 (hg.trans h2)
        · exact hproj (-b 14) (a 14) (by nlinarith only [h14.1]) (hg.trans h3)
      have hc13 := h13.2.2.2.2.1
      have hc14 := h14.2.2.2.2.1
      norm_num at hc13 hc14
      have hx13_le_y13 : x 13 ≤ y 13 := by linarith only [hc13.2.1.1]
      have hx13_hi : x 13 ≤ (4661 / 2000 : ℝ) := by linarith only [hx13_le_y13, hy13_hi]
      have hy13_lo : (46 / 25 : ℝ) ≤ y 13 := by linarith only [hx13, hx13_le_y13]
      have hy14_le_x14 : y 14 ≤ x 14 := by linarith only [hc14.2.1.1]
      have hx14_lo : (46 / 25 : ℝ) ≤ x 14 := by linarith only [hy14, hy14_le_x14]
      have hx14_hi : x 14 ≤ (2655 / 1000 : ℝ) := by
        linarith only [hy14, hc14.2.2.2]
      have hy14_hi : y 14 ≤ (4661 / 2000 : ℝ) := by
        have hsum : y 14 + x 14 ≤ (4661 / 1000 : ℝ) := by linarith only [hc14.2.2.1]
        linarith only [hy14_le_x14, hsum]
      have hdx_lo : (-981 / 2000 : ℝ) ≤ x 14 - x 13 := by linarith only [hx13_hi, hx14_lo]
      have hdx_hi : x 14 - x 13 ≤ (815 / 1000 : ℝ) := by linarith only [hx13, hx14_hi]
      have hdy_lo : (-981 / 2000 : ℝ) ≤ y 14 - y 13 := by linarith only [hy13_hi, hy14]
      have hdy_hi : y 14 - y 13 ≤ (981 / 2000 : ℝ) := by linarith only [hy13_lo, hy14_hi]
      have hdx2 : (x 14 - x 13) ^ 2 ≤ (815 / 1000 : ℝ) ^ 2 := by nlinarith only [hdx_lo, hdx_hi]
      have hdy2 : (y 14 - y 13) ^ 2 ≤ (981 / 2000 : ℝ) ^ 2 := by nlinarith only [hdy_lo, hdy_hi]
      linarith only [hdist, hdx2, hdy2]
