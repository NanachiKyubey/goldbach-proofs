import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

theorem Conjectures.Cuts.Taske8680192e1fbb8c8e8de49c0 : (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); have x2 : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop := fun (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ) => ∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6); have x3 : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop := fun (x3 x4 x5 x6 : Fin (17 : ℕ) → ℝ) => ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x3 x7) (x4 x7) (x5 x7) (x6 x7) x10 x11 → ¬x1 (x3 x8) (x4 x8) (x5 x8) (x6 x8) x10 x11; ∀ (x4 x5 x6 x7 : Fin (17 : ℕ) → ℝ), x2 x4 x5 x6 x7 → x3 x4 x5 x6 x7 → (∃ (x10 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x6 x10| + |x7 x10|) → (∀ (x11 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x6 x11| + |x7 x11| → (1 : ℝ) < x4 x11 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x4 x11 ∧ (1 : ℝ) < x5 x11 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x5 x11) → ∃ (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ) (x14 : Fin (17 : ℕ) → ℝ) (x15 : Fin (17 : ℕ) → ℝ), x2 x12 x13 x14 x15 ∧ x3 x12 x13 x14 x15 ∧ (∃ (x16 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x14 x16| + |x15 x16|) ∧ (∀ (x16 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x14 x16| + |x15 x16| → (1 : ℝ) < x12 x16 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x12 x16 ∧ (1 : ℝ) < x13 x16 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x13 x16) ∧ ∑ x16 : Fin (17 : ℕ), x12 x16 ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ) ∧ ∑ x16 : Fin (17 : ℕ), x13 x16 ≤ (17 : ℝ) * (4661 / 1000 : ℝ) / (2 : ℝ)) := by
  intro inside box disj px py dx dy hbox hdisj htilt hall
  have hinsideX : ∀ (x y a b X Y : ℝ), inside ((4661 / 1000 : ℝ) - x) y (-a) b X Y ↔ inside x y a b ((4661 / 1000 : ℝ) - X) Y := by
    intro x y a b X Y
    simp only [inside]
    have e1 : (-a) * (X - ((4661 / 1000 : ℝ) - x)) + b * (Y - y) = a * (((4661 / 1000 : ℝ) - X) - x) + b * (Y - y) := by ring
    have e2 : -b * (X - ((4661 / 1000 : ℝ) - x)) + (-a) * (Y - y) = -(-b * (((4661 / 1000 : ℝ) - X) - x) + a * (Y - y)) := by ring
    rw [e1, e2, abs_neg]
  have hinsideY : ∀ (x y a b X Y : ℝ), inside x ((4661 / 1000 : ℝ) - y) a (-b) X Y ↔ inside x y a b X ((4661 / 1000 : ℝ) - Y) := by
    intro x y a b X Y
    simp only [inside]
    have e1 : a * (X - x) + (-b) * (Y - ((4661 / 1000 : ℝ) - y)) = a * (X - x) + b * (((4661 / 1000 : ℝ) - Y) - y) := by ring
    have e2 : -(-b) * (X - x) + a * (Y - ((4661 / 1000 : ℝ) - y)) = -(-b * (X - x) + a * (((4661 / 1000 : ℝ) - Y) - y)) := by ring
    rw [e1, e2, abs_neg]
  have hinsideXY : ∀ (x y a b X Y : ℝ), inside ((4661 / 1000 : ℝ) - x) ((4661 / 1000 : ℝ) - y) (-a) (-b) X Y ↔ inside x y a b ((4661 / 1000 : ℝ) - X) ((4661 / 1000 : ℝ) - Y) := by
    intro x y a b X Y
    simp only [inside]
    have e1 : (-a) * (X - ((4661 / 1000 : ℝ) - x)) + (-b) * (Y - ((4661 / 1000 : ℝ) - y)) = a * (((4661 / 1000 : ℝ) - X) - x) + b * (((4661 / 1000 : ℝ) - Y) - y) := by ring
    have e2 : -(-b) * (X - ((4661 / 1000 : ℝ) - x)) + (-a) * (Y - ((4661 / 1000 : ℝ) - y)) = -b * (((4661 / 1000 : ℝ) - X) - x) + a * (((4661 / 1000 : ℝ) - Y) - y) := by ring
    rw [e1, e2]
  have hboxX : box (fun k => (4661 / 1000 : ℝ) - px k) py (fun k => -dx k) dy := by
    intro k
    obtain ⟨h1, h2, h3, h4, h5⟩ := hbox k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h3
    · have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) = px k := by ring
      rw [hh]
      simpa using h2
    · simpa using h4
    · simpa using h5
  have hboxY : box px (fun k => (4661 / 1000 : ℝ) - py k) dx (fun k => -dy k) := by
    intro k
    obtain ⟨h1, h2, h3, h4, h5⟩ := hbox k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h5
    · have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - py k) = py k := by ring
      rw [hh]
      simpa using h4
  have hboxXY : box (fun k => (4661 / 1000 : ℝ) - px k) (fun k => (4661 / 1000 : ℝ) - py k) (fun k => -dx k) (fun k => -dy k) := by
    intro k
    obtain ⟨h1, h2, h3, h4, h5⟩ := hbox k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using h1
    · simpa using h3
    · have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) = px k := by ring
      rw [hh]
      simpa using h2
    · simpa using h5
    · have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - py k) = py k := by ring
      rw [hh]
      simpa using h4
  have hdisjX : ∀ u v : Fin 17, u ≠ v → ∀ X Y : ℝ, inside ((4661 / 1000 : ℝ) - px u) (py u) (-dx u) (dy u) X Y → ¬ inside ((4661 / 1000 : ℝ) - px v) (py v) (-dx v) (dy v) X Y := by
    intro u v huv X Y h1 h2
    exact hdisj u v huv ((4661 / 1000 : ℝ) - X) Y ((hinsideX (px u) (py u) (dx u) (dy u) X Y).mp h1) ((hinsideX (px v) (py v) (dx v) (dy v) X Y).mp h2)
  have hdisjY : ∀ u v : Fin 17, u ≠ v → ∀ X Y : ℝ, inside (px u) ((4661 / 1000 : ℝ) - py u) (dx u) (-dy u) X Y → ¬ inside (px v) ((4661 / 1000 : ℝ) - py v) (dx v) (-dy v) X Y := by
    intro u v huv X Y h1 h2
    exact hdisj u v huv X ((4661 / 1000 : ℝ) - Y) ((hinsideY (px u) (py u) (dx u) (dy u) X Y).mp h1) ((hinsideY (px v) (py v) (dx v) (dy v) X Y).mp h2)
  have hdisjXY : ∀ u v : Fin 17, u ≠ v → ∀ X Y : ℝ, inside ((4661 / 1000 : ℝ) - px u) ((4661 / 1000 : ℝ) - py u) (-dx u) (-dy u) X Y → ¬ inside ((4661 / 1000 : ℝ) - px v) ((4661 / 1000 : ℝ) - py v) (-dx v) (-dy v) X Y := by
    intro u v huv X Y h1 h2
    exact hdisj u v huv ((4661 / 1000 : ℝ) - X) ((4661 / 1000 : ℝ) - Y) ((hinsideXY (px u) (py u) (dx u) (dy u) X Y).mp h1) ((hinsideXY (px v) (py v) (dx v) (dy v) X Y).mp h2)
  have htiltX : (∃ k : Fin 17, (109 / 100 : ℝ) < |(-dx k)| + |dy k|) ↔ (∃ k : Fin 17, (109 / 100 : ℝ) < |dx k| + |dy k|) := by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk⟩
  have htiltY : (∃ k : Fin 17, (109 / 100 : ℝ) < |dx k| + |(-dy k)|) ↔ (∃ k : Fin 17, (109 / 100 : ℝ) < |dx k| + |dy k|) := by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk⟩
  have htiltXY : (∃ k : Fin 17, (109 / 100 : ℝ) < |(-dx k)| + |(-dy k)|) ↔ (∃ k : Fin 17, (109 / 100 : ℝ) < |dx k| + |dy k|) := by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by simpa using hk⟩
  have hinnerX : ∀ k : Fin 17, (109 / 100 : ℝ) < |(-dx k)| + |dy k| → (1 : ℝ) < ((4661 / 1000 : ℝ) - px k) ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) ∧ (1 : ℝ) < py k ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - py k := by
    intro k hk
    have hk' : (109 / 100 : ℝ) < |dx k| + |dy k| := by simpa using hk
    obtain ⟨h1, h2, h3, h4⟩ := hall k hk'
    refine ⟨h2, ?_, h3, h4⟩
    have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) = px k := by ring
    rw [hh]; exact h1
  have hinnerY : ∀ k : Fin 17, (109 / 100 : ℝ) < |dx k| + |(-dy k)| → (1 : ℝ) < px k ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - px k ∧ (1 : ℝ) < ((4661 / 1000 : ℝ) - py k) ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - py k) := by
    intro k hk
    have hk' : (109 / 100 : ℝ) < |dx k| + |dy k| := by simpa using hk
    obtain ⟨h1, h2, h3, h4⟩ := hall k hk'
    refine ⟨h1, h2, h4, ?_⟩
    have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - py k) = py k := by ring
    rw [hh]; exact h3
  have hinnerXY : ∀ k : Fin 17, (109 / 100 : ℝ) < |(-dx k)| + |(-dy k)| → (1 : ℝ) < ((4661 / 1000 : ℝ) - px k) ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) ∧ (1 : ℝ) < ((4661 / 1000 : ℝ) - py k) ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - py k) := by
    intro k hk
    have hk' : (109 / 100 : ℝ) < |dx k| + |dy k| := by simpa using hk
    obtain ⟨h1, h2, h3, h4⟩ := hall k hk'
    have hh1 : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) = px k := by ring
    have hh2 : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - py k) = py k := by ring
    refine ⟨h2, ?_, h4, ?_⟩
    · rw [hh1]; exact h1
    · rw [hh2]; exact h3
  have hsumX : (∑ k : Fin 17, ((4661 / 1000 : ℝ) - px k)) = 17 * (4661 / 1000 : ℝ) - ∑ k : Fin 17, px k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsumY : (∑ k : Fin 17, ((4661 / 1000 : ℝ) - py k)) = 17 * (4661 / 1000 : ℝ) - ∑ k : Fin 17, py k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  by_cases hx : (∑ k : Fin 17, px k) ≤ 17 * (4661 / 1000 : ℝ) / 2
  · by_cases hy : (∑ k : Fin 17, py k) ≤ 17 * (4661 / 1000 : ℝ) / 2
    · exact ⟨px, py, dx, dy, hbox, hdisj, htilt, hall, hx, hy⟩
    · refine ⟨px, fun k => (4661 / 1000 : ℝ) - py k, dx, fun k => -dy k, hboxY, hdisjY, ?_, hinnerY, hx, ?_⟩
      · exact htiltY.mpr htilt
      · rw [hsumY]
        push_neg at hy
        linarith
  · by_cases hy : (∑ k : Fin 17, py k) ≤ 17 * (4661 / 1000 : ℝ) / 2
    · refine ⟨fun k => (4661 / 1000 : ℝ) - px k, py, fun k => -dx k, dy, hboxX, hdisjX, ?_, hinnerX, ?_, hy⟩
      · exact htiltX.mpr htilt
      · rw [hsumX]
        push_neg at hx
        linarith
    · refine ⟨fun k => (4661 / 1000 : ℝ) - px k, fun k => (4661 / 1000 : ℝ) - py k, fun k => -dx k, fun k => -dy k, hboxXY, hdisjXY, ?_, hinnerXY, ?_, ?_⟩
      · exact htiltXY.mpr htilt
      · rw [hsumX]
        push_neg at hx
        linarith
      · rw [hsumY]
        push_neg at hy
        linarith

