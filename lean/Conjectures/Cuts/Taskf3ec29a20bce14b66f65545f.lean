import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

theorem Conjectures.Cuts.Taskf3ec29a20bce14b66f65545f : (have x1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop := fun (x1 x2 x3 x4 x5 x6 : ℝ) => |x3 * (x5 - x1) + x4 * (x6 - x2)| < (1 / 2 : ℝ) ∧ |-x4 * (x5 - x1) + x3 * (x6 - x2)| < (1 / 2 : ℝ); have x2 : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop := fun (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ) => ∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((4661 / 1000 : ℝ) - x3 x6); have x3 : (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → (Fin (17 : ℕ) → ℝ) → Prop := fun (x3 x4 x5 x6 : Fin (17 : ℕ) → ℝ) => ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), x1 (x3 x7) (x4 x7) (x5 x7) (x6 x7) x10 x11 → ¬x1 (x3 x8) (x4 x8) (x5 x8) (x6 x8) x10 x11; ∀ (x4 x5 x6 x7 : Fin (17 : ℕ) → ℝ), x2 x4 x5 x6 x7 → x3 x4 x5 x6 x7 → (∃ (x10 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x6 x10| + |x7 x10| ∧ (x4 x10 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x4 x10 ≤ (1 : ℝ) ∨ x5 x10 ≤ (1 : ℝ) ∨ (4661 / 1000 : ℝ) - x5 x10 ≤ (1 : ℝ))) → ∃ (x11 : Fin (17 : ℕ) → ℝ) (x12 : Fin (17 : ℕ) → ℝ) (x13 : Fin (17 : ℕ) → ℝ) (x14 : Fin (17 : ℕ) → ℝ), x2 x11 x12 x13 x14 ∧ x3 x11 x12 x13 x14 ∧ ∃ (x15 : Fin (17 : ℕ)), (109 / 100 : ℝ) < |x13 x15| + |x14 x15| ∧ x11 x15 ≤ (1 : ℝ)) := by
  intro inside box disj px py dx dy hbox hdisj hwit
  have hbox0 : box px py dx dy := hbox
  have hdisj0 : ∀ i j : Fin 17, i ≠ j → ∀ X Y : ℝ, inside (px i) (py i) (dx i) (dy i) X Y → ¬ inside (px j) (py j) (dx j) (dy j) X Y := hdisj
  obtain ⟨i, htilt, hwall⟩ := hwit
  rcases hwall with hL | hR | hBot | hTop
  · exact ⟨px, py, dx, dy, hbox0, hdisj0, i, htilt, hL⟩
  · -- right wall: reflect x -> s - x
    have insideH : ∀ (x y a b X Y : ℝ), inside ((4661 / 1000 : ℝ) - x) y (-a) b X Y ↔ inside x y a b ((4661 / 1000 : ℝ) - X) Y := by
      intro x y a b X Y
      simp only [inside]
      have e1 : (-a) * (X - ((4661 / 1000 : ℝ) - x)) + b * (Y - y) = a * (((4661 / 1000 : ℝ) - X) - x) + b * (Y - y) := by ring
      have e2 : -b * (X - ((4661 / 1000 : ℝ) - x)) + (-a) * (Y - y) = -(-b * (((4661 / 1000 : ℝ) - X) - x) + a * (Y - y)) := by ring
      rw [e1, e2, abs_neg]
    have hboxH : box (fun k => (4661 / 1000 : ℝ) - px k) py (fun k => -dx k) dy := by
      intro k
      obtain ⟨h1, h2, h3, h4, h5⟩ := hbox0 k
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [add_comm] using h1
      · simpa [add_comm] using h3
      · have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) = px k := by ring
        rw [hh]
        simpa [add_comm] using h2
      · simpa [add_comm] using h4
      · simpa [add_comm] using h5
    have hdisjH : ∀ i j : Fin 17, i ≠ j → ∀ X Y : ℝ, inside ((4661 / 1000 : ℝ) - px i) (py i) (-dx i) (dy i) X Y → ¬ inside ((4661 / 1000 : ℝ) - px j) (py j) (-dx j) (dy j) X Y := by
      intro a b hab X Y h1 h2
      exact hdisj0 a b hab ((4661 / 1000 : ℝ) - X) Y ((insideH (px a) (py a) (dx a) (dy a) X Y).mp h1) ((insideH (px b) (py b) (dx b) (dy b) X Y).mp h2)
    refine ⟨fun k => (4661 / 1000 : ℝ) - px k, py, fun k => -dx k, dy, hboxH, hdisjH, i, ?_, ?_⟩
    · simpa [add_comm] using htilt
    · simpa using hR
  · -- bottom: rotate (x,y) -> (y, s - x)
    have insideR : ∀ (x y a b X Y : ℝ), inside y ((4661 / 1000 : ℝ) - x) b (-a) X Y ↔ inside x y a b ((4661 / 1000 : ℝ) - Y) X := by
      intro x y a b X Y
      simp only [inside]
      have e1 : b * (X - y) + (-a) * (Y - ((4661 / 1000 : ℝ) - x)) = a * (((4661 / 1000 : ℝ) - Y) - x) + b * (X - y) := by ring
      have e2 : -(-a) * (X - y) + b * (Y - ((4661 / 1000 : ℝ) - x)) = -b * (((4661 / 1000 : ℝ) - Y) - x) + a * (X - y) := by ring
      rw [e1, e2]
    have hboxR : box py (fun k => (4661 / 1000 : ℝ) - px k) dy (fun k => -dx k) := by
      intro k
      obtain ⟨h1, h2, h3, h4, h5⟩ := hbox0 k
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [add_comm] using h1
      · simpa [add_comm] using h4
      · simpa [add_comm] using h5
      · simpa [add_comm] using h3
      · have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - px k) = px k := by ring
        rw [hh]
        simpa [add_comm] using h2
    have hdisjR : ∀ i j : Fin 17, i ≠ j → ∀ X Y : ℝ, inside (py i) ((4661 / 1000 : ℝ) - px i) (dy i) (-dx i) X Y → ¬ inside (py j) ((4661 / 1000 : ℝ) - px j) (dy j) (-dx j) X Y := by
      intro a b hab X Y h1 h2
      exact hdisj0 a b hab ((4661 / 1000 : ℝ) - Y) X ((insideR (px a) (py a) (dx a) (dy a) X Y).mp h1) ((insideR (px b) (py b) (dx b) (dy b) X Y).mp h2)
    refine ⟨py, fun k => (4661 / 1000 : ℝ) - px k, dy, fun k => -dx k, hboxR, hdisjR, i, ?_, ?_⟩
    · simpa [add_comm] using htilt
    · simpa using hBot
  · -- top: rotate (x,y) -> (s - y, x)
    have insideT : ∀ (x y a b X Y : ℝ), inside ((4661 / 1000 : ℝ) - y) x (-b) a X Y ↔ inside x y a b Y ((4661 / 1000 : ℝ) - X) := by
      intro x y a b X Y
      simp only [inside]
      have e1 : (-b) * (X - ((4661 / 1000 : ℝ) - y)) + a * (Y - x) = a * (Y - x) + b * (((4661 / 1000 : ℝ) - X) - y) := by ring
      have e2 : -a * (X - ((4661 / 1000 : ℝ) - y)) + (-b) * (Y - x) = -b * (Y - x) + a * (((4661 / 1000 : ℝ) - X) - y) := by ring
      rw [e1, e2]
    have hboxT : box (fun k => (4661 / 1000 : ℝ) - py k) px (fun k => -dy k) dx := by
      intro k
      obtain ⟨h1, h2, h3, h4, h5⟩ := hbox0 k
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [add_comm] using h1
      · simpa [add_comm] using h5
      · have hh : (4661 / 1000 : ℝ) - ((4661 / 1000 : ℝ) - py k) = py k := by ring
        rw [hh]
        simpa [add_comm] using h4
      · simpa [add_comm] using h2
      · simpa [add_comm] using h3
    have hdisjT : ∀ i j : Fin 17, i ≠ j → ∀ X Y : ℝ, inside ((4661 / 1000 : ℝ) - py i) (px i) (-dy i) (dx i) X Y → ¬ inside ((4661 / 1000 : ℝ) - py j) (px j) (-dy j) (dx j) X Y := by
      intro a b hab X Y h1 h2
      exact hdisj0 a b hab Y ((4661 / 1000 : ℝ) - X) ((insideT (px a) (py a) (dx a) (dy a) X Y).mp h1) ((insideT (px b) (py b) (dx b) (dy b) X Y).mp h2)
    refine ⟨fun k => (4661 / 1000 : ℝ) - py k, px, fun k => -dy k, dx, hboxT, hdisjT, i, ?_, ?_⟩
    · simpa [add_comm] using htilt
    · simpa using hTop

