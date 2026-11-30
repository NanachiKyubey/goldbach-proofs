import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

theorem Conjectures.Cuts.Taske363dc56707ad1b62af75ebf : (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); ∀ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6)) → (∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x2 x7) (x3 x7) (x4 x7) (x5 x7) x10 x11 → ¬x1 (x2 x8) (x3 x8) (x4 x8) (x5 x8) x10 x11) → (∃ (x8 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x8| + |x5 x8|) → (∀ (x9 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x4 x9| + |x5 x9| → (1 : ℝ) < x2 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x2 x9 ∧ (1 : ℝ) < x3 x9 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x3 x9) → ∃ (x10 : Fin (17 : ℕ) → ℝ) (x11 : Fin (17 : ℕ) → ℝ) (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ), (∀ (x14 : Fin (17 : ℕ)), x12 x14 ^ (2 : ℕ) + x13 x14 ^ (2 : ℕ) = (1 : ℝ) ∧ |x12 x14| + |x13 x14| ≤ (2 : ℝ) * x10 x14 ∧ |x12 x14| + |x13 x14| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x10 x14) ∧ |x12 x14| + |x13 x14| ≤ (2 : ℝ) * x11 x14 ∧ |x12 x14| + |x13 x14| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x11 x14)) ∧ (∀ (x14 x15 : Fin (17 : ℕ)), x14 ≠ x15 → ∀ (x17 x18 : ℝ), x1 (x10 x14) (x11 x14) (x12 x14) (x13 x14) x17 x18 → ¬x1 (x10 x15) (x11 x15) (x12 x15) (x13 x15) x17 x18) ∧ (∃ (x14 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x12 x14| + |x13 x14|) ∧ (∀ (x14 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x12 x14| + |x13 x14| → (1 : ℝ) < x10 x14 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x10 x14 ∧ (1 : ℝ) < x11 x14 ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - x11 x14) ∧ ∃ (x14 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x12 x14| + |x13 x14| ∧ x10 x14 ≤ (4661 / 2000 : ℝ)) := by
  intro inside px py dx dy hbox hdisj htilt hall
  obtain ⟨i, hi⟩ := htilt
  by_cases hL : px i ≤ (4661 / 2000 : ℝ)
  · exact ⟨px, py, dx, dy, hbox, hdisj, ⟨i, hi⟩, hall, ⟨i, hi, hL⟩⟩
  · push_neg at hL
    have insideH : ∀ (x y a b X Y : ℝ), inside ((4661 / 1000 : ℝ) - x) y (-a) b X Y ↔ inside x y a b ((4661 / 1000 : ℝ) - X) Y := by
      intro x y a b X Y
      simp only [inside]
      have e1 : (-a) * (X - ((4661 / 1000 : ℝ) - x)) + b * (Y - y) = a * (((4661 / 1000 : ℝ) - X) - x) + b * (Y - y) := by ring
      have e2 : -b * (X - ((4661 / 1000 : ℝ) - x)) + (-a) * (Y - y) = -(-b * (((4661 / 1000 : ℝ) - X) - x) + a * (Y - y)) := by ring
      rw [e1, e2, abs_neg]
    have hboxH : ∀ k, (-dx k) ^ 2 + dy k ^ 2 = 1 ∧ |-dx k| + |dy k| ≤ 2 * ((4661 / 1000 : ℝ) - px k) ∧ |-dx k| + |dy k| ≤ 2 * ((4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k)) ∧ |-dx k| + |dy k| ≤ 2 * py k ∧ |-dx k| + |dy k| ≤ 2 * ((4661 / 1000 : ℝ) - py k) := by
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
    have hdisjH : ∀ u v : Fin 17, u ≠ v → ∀ X Y : ℝ, inside ((4661 / 1000 : ℝ) - px u) (py u) (-dx u) (dy u) X Y → ¬ inside ((4661 / 1000 : ℝ) - px v) (py v) (-dx v) (dy v) X Y := by
      intro u v huv X Y h1 h2
      exact hdisj u v huv ((4661 / 1000 : ℝ) - X) Y ((insideH (px u) (py u) (dx u) (dy u) X Y).mp h1) ((insideH (px v) (py v) (dx v) (dy v) X Y).mp h2)
    have hallH : ∀ k, (109 / 100 : ℝ) < |(-dx k)| + |dy k| → (1 : ℝ) < ((4661 / 1000 : ℝ) - px k) ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) ∧ (1 : ℝ) < py k ∧ (1 : ℝ) < (4661 / 1000 : ℝ) - py k := by
      intro k hk
      have hk' : (109 / 100 : ℝ) < |dx k| + |dy k| := by simpa using hk
      obtain ⟨h1, h2, h3, h4⟩ := hall k hk'
      refine ⟨h2, ?_, h3, h4⟩
      have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) = px k := by ring
      rw [hh]
      exact h1
    refine ⟨fun k => (4661 / 1000 : ℝ) - px k, py, fun k => -dx k, dy, hboxH, hdisjH, ⟨i, ?_⟩, hallH, ⟨i, ?_, ?_⟩⟩
    · simpa using hi
    · simpa using hi
    · have hh : (4661 / 1000 : ℝ) - px i ≤ (4661 / 2000 : ℝ) := by linarith
      simpa using hh

