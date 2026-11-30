import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 装箱单调性：若 17 个单位正方形能装进边长 s，则也能装进任意更大的边长 s'。
-- child 1 en: Monotonicity of packing: if seventeen unit squares fit in side length s, they also fit in any larger side length s'.
-- child 2 zh: 边长恰为 467553/100000 的正方形装不下 17 个两两不重叠的单位正方形（该常数值不可行）。
-- child 2 en: Seventeen pairwise non-overlapping unit squares do not fit in a square whose side length is exactly 467553/100000.

theorem Conjectures.Cuts.Cutb94248740774eee10f9797b0
    (h₁ : ∀ s s' : ℝ, s ≤ s' →
      (0 ≤ s ∧ ∃ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ x6 : Fin (17 : ℕ), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (s - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (s - x3 x6)) ∧
        ∀ x6 x7 : Fin (17 : ℕ), x6 ≠ x7 → ∀ x9 x10 : ℝ,
          |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧
          |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) →
          ¬ (|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧
             |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))) →
      (0 ≤ s' ∧ ∃ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ x6 : Fin (17 : ℕ), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (s' - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (s' - x3 x6)) ∧
        ∀ x6 x7 : Fin (17 : ℕ), x6 ≠ x7 → ∀ x9 x10 : ℝ,
          |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧
          |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) →
          ¬ (|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧
             |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))))
    (h₂ : ¬ (0 ≤ (467553 / 100000 : ℝ) ∧ ∃ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
        (∀ x6 : Fin (17 : ℕ), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x6) ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
          |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x3 x6)) ∧
        ∀ x6 x7 : Fin (17 : ℕ), x6 ≠ x7 → ∀ x9 x10 : ℝ,
          |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧
          |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) →
          ¬ (|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧
             |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ)))) :
    (∀ (x1 : ℝ), (∃ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * (x1 - x3 x6)) ∧ ∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧ |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) → ¬(|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧ |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1) := by
  intro x1 hp
  by_contra hlt
  push_neg at hlt
  obtain ⟨x2, x3, x4, x5, hc, hsep⟩ := hp
  have hnn : (0 : ℝ) ≤ |x4 0| + |x5 0| := by positivity
  have hx2pos : (0 : ℝ) ≤ x2 0 := by
    have hA := (hc 0).2.1
    linarith
  have hx1ge : x2 0 ≤ x1 := by
    have hB := (hc 0).2.2.1
    linarith
  have hx1pos : (0 : ℝ) ≤ x1 := le_trans hx2pos hx1ge
  have hfitsL : (0 ≤ (467553 / 100000 : ℝ) ∧ ∃ (x2 x3 x4 x5 : Fin (17 : ℕ) → ℝ),
      (∀ x6 : Fin (17 : ℕ), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧
        |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧
        |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x6) ∧
        |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧
        |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x3 x6)) ∧
      ∀ x6 x7 : Fin (17 : ℕ), x6 ≠ x7 → ∀ x9 x10 : ℝ,
        |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧
        |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) →
        ¬ (|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧
           |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ))) :=
    h₁ x1 (467553 / 100000 : ℝ) (le_of_lt hlt) ⟨hx1pos, ⟨x2, x3, x4, x5, hc, hsep⟩⟩
  exact h₂ hfitsL
