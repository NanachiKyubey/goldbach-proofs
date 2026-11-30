import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

-- child 1 zh: 排除 T1528 占格分支 3.1.1.0（在分支 3.1.1 基础上要求第 14 块正弦非正）。
-- child 1 en: Exclude T1528 occupancy branch 3.1.1.0 (branch 3.1.1 with square 14 nonpositive sine).
-- child 2 zh: 排除 T1528 占格分支 3.1.1.1（在分支 3.1.1 基础上要求第 14 块正弦非负）。
-- child 2 en: Exclude T1528 occupancy branch 3.1.1.1 (branch 3.1.1 with square 14 nonnegative sine).

theorem Conjectures.Cuts.Cut1cfc02c0aef4987f107b18f2
    (h₁ :
      have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2
      have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3)
      have x3 : ℕ := (13000 : ℕ)
      have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>
        if (↑x4 : ℕ) < (13 : ℕ) then
          have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ)
          (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)
        else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6
      have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>
        have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ)
        x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|
      have s : ℝ := (4661 / 1000 : ℝ)
      ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),
        (∀ (i : Fin (17 : ℕ)),
          have w := x8 i + |x9 i|
          x8 i ^ (2 : ℕ) + x9 i ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 i| ≤ x8 i ∧
          |(2 : ℝ) * x6 i - s| ≤ s - w ∧ |(2 : ℝ) * x7 i - s| ≤ s - w ∧
          x4 i (x6 i + (3 / 400 : ℝ)) (x7 i + (3 / 400 : ℝ)) ∧
          ((↑i : ℕ) = 13 → (0 : ℝ) ≤ x9 i ∧ (4661 / 2000 : ℝ) ≤ x7 i ∧ x6 i ≤ (47 / 25 : ℝ)) ∧
          ((↑i : ℕ) = 15 → (0 : ℝ) ≤ x9 i ∧ (139 / 50 : ℝ) ≤ x7 i) ∧
          ((↑i : ℕ) = 14 → x9 i ≤ (0 : ℝ))) →
        (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) →
        False)
    (h₂ :
      have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2
      have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3)
      have x3 : ℕ := (13000 : ℕ)
      have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>
        if (↑x4 : ℕ) < (13 : ℕ) then
          have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ)
          (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)
        else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6
      have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>
        have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ)
        x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|
      have s : ℝ := (4661 / 1000 : ℝ)
      ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ),
        (∀ (i : Fin (17 : ℕ)),
          have w := x8 i + |x9 i|
          x8 i ^ (2 : ℕ) + x9 i ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 i| ≤ x8 i ∧
          |(2 : ℝ) * x6 i - s| ≤ s - w ∧ |(2 : ℝ) * x7 i - s| ≤ s - w ∧
          x4 i (x6 i + (3 / 400 : ℝ)) (x7 i + (3 / 400 : ℝ)) ∧
          ((↑i : ℕ) = 13 → (0 : ℝ) ≤ x9 i ∧ (4661 / 2000 : ℝ) ≤ x7 i ∧ x6 i ≤ (47 / 25 : ℝ)) ∧
          ((↑i : ℕ) = 15 → (0 : ℝ) ≤ x9 i ∧ (139 / 50 : ℝ) ≤ x7 i) ∧
          ((↑i : ℕ) = 14 → (0 : ℝ) ≤ x9 i)) →
        (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) →
        False) :
    (have x1 : ℝ → ℝ → Prop := fun (x1 x2 : ℝ) => x1 ≤ x2 ∧ (74475237 : ℝ) ≤ (-1448175 : ℝ) * x1 + (38311375 : ℝ) * x2; have x2 : ℝ → ℝ → Prop := fun (x2 x3 : ℝ) => (143 : ℝ) ≤ (100 : ℝ) * x2 ∧ x1 x2 x3 ∧ x1 x2 ((1169 / 250 : ℝ) - x3); have x3 : ℕ := (13000 : ℕ); have x4 : Fin (17 : ℕ) → ℝ → ℝ → Prop := fun (x4 : Fin (17 : ℕ)) (x5 x6 : ℝ) =>   if (↑x4 : ℕ) < (13 : ℕ) then     have x7 : ℕ := (6575755043797626883362973777517375032460904340008643419381187058843853652786329275442325589044895010914296743935326962473934051064937564529919721456197446529617433626863667570094374554435505655348835140643550311500 : ℕ) / (x3 ^ (4 : ℕ)) ^ (↑x4 : ℕ);     (↑(x7 % x3) : ℝ) ≤ (3000 : ℝ) * x5 ∧ (3000 : ℝ) * x5 ≤ (↑(x7 / x3 % x3) : ℝ) ∧ (↑(x7 / x3 ^ (2 : ℕ) % x3) : ℝ) ≤ (3000 : ℝ) * x6 ∧ (3000 : ℝ) * x6 ≤ (↑(x7 / x3 ^ (3 : ℕ) % x3) : ℝ)   else if (↑x4 : ℕ) = (13 : ℕ) then x2 x5 x6 else if (↑x4 : ℕ) = (14 : ℕ) then x2 x6 x5 else if (↑x4 : ℕ) = (15 : ℕ) then x2 ((1169 / 250 : ℝ) - x6) x5 else x2 ((1169 / 250 : ℝ) - x5) x6; have x5 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x5 x6 x7 x8 x9 x10 : ℝ) =>   have x11 : ℝ := ((1 : ℝ) + |x7 * x9 + x8 * x10| + |x7 * x10 - x8 * x9|) / (2 : ℝ);   x11 ≤ |x7 * x5 + x8 * x6| ∨ x11 ≤ |-x8 * x5 + x7 * x6| ∨ x11 ≤ |x9 * x5 + x10 * x6| ∨ x11 ≤ |-x10 * x5 + x9 * x6|; ∀ (x6 x7 x8 x9 : Fin (17 : ℕ) → ℝ), (∀ (x10 : Fin (17 : ℕ)), x8 x10 ^ (2 : ℕ) + x9 x10 ^ (2 : ℕ) = (1 : ℝ) ∧ |x9 x10| ≤ x8 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * x6 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x6 x10) ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * x7 x10 ∧ x8 x10 + |x9 x10| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x7 x10) ∧ x4 x10 (x6 x10 + (3 / 400 : ℝ)) (x7 x10 + (3 / 400 : ℝ))) → (0 : ℝ) ≤ x9 (13 : Fin (17 : ℕ)) ∧ (4661 / 2000 : ℝ) ≤ x7 (13 : Fin (17 : ℕ)) ∧ x6 (13 : Fin (17 : ℕ)) ≤ (47 / 25 : ℝ) ∧ (0 : ℝ) ≤ x9 (15 : Fin (17 : ℕ)) ∧ (139 / 50 : ℝ) ≤ x7 (15 : Fin (17 : ℕ)) → (∀ (x12 x13 : Fin (17 : ℕ)), x12 ≠ x13 → x5 (x6 x13 - x6 x12) (x7 x13 - x7 x12) (x8 x12) (x9 x12) (x8 x13) (x9 x13)) → False) := by
  intro _ _ _ _ _ x6 x7 x8 x9 hbox hbr hsep
  rcases hbr with ⟨hb13, hy13, hx13, hb15, hy15⟩
  rcases le_total (x9 (14 : Fin (17 : ℕ))) (0 : ℝ) with hb14 | hb14
  · refine h₁ x6 x7 x8 x9 (fun i => ?_) hsep
    rcases hbox i with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, h7, ?_, ?_, ?_⟩
    · intro hi; have heq : i = (13 : Fin 17) := Fin.ext hi; subst heq; exact ⟨hb13, hy13, hx13⟩
    · intro hi; have heq : i = (15 : Fin 17) := Fin.ext hi; subst heq; exact ⟨hb15, hy15⟩
    · intro hi; have heq : i = (14 : Fin 17) := Fin.ext hi; subst heq; exact hb14
  · refine h₂ x6 x7 x8 x9 (fun i => ?_) hsep
    rcases hbox i with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, h7, ?_, ?_, ?_⟩
    · intro hi; have heq : i = (13 : Fin 17) := Fin.ext hi; subst heq; exact ⟨hb13, hy13, hx13⟩
    · intro hi; have heq : i = (15 : Fin 17) := Fin.ext hi; subst heq; exact ⟨hb15, hy15⟩
    · intro hi; have heq : i = (14 : Fin 17) := Fin.ext hi; subst heq; exact hb14
