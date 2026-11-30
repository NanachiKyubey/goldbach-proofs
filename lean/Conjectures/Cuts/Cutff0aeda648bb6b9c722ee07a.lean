import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 向下单调闭包：任何不超过常数 L 的装填可原样提升为边长恰为 L 的装填。
-- child 1 en: Downward monotone closure: any packing with side at most L lifts unchanged to side exactly L.
-- child 2 zh: 精确常数排除：边长恰为 467553/100000 时不存在装填。
-- child 2 en: Exact-constant exclusion: no packing exists at side exactly 467553/100000.

theorem Conjectures.Cuts.Cutff0aeda648bb6b9c722ee07a
    (h₁ : ∀ (s : ℝ), s ≤ (467553 / 100000 : ℝ) →
      (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ),
        (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x4 x8) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x5 x8)) ∧
        ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ),
          |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧
          |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) →
          ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧
            |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) →
      (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ),
        (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x4 x8) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x5 x8)) ∧
        ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ),
          |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧
          |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) →
          ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧
            |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))))
    (h₂ : ¬ (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ),
        (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x4 x8) ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧
          |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x5 x8)) ∧
        ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ),
          |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧
          |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) →
          ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧
            |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))) :
    (∀ (x1 : ℝ), (4661 / 1000 : ℝ) < x1 → x1 ≤ (5 : ℝ) → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1) := by
  intro x1 hxgt hxle hp
  by_cases h : (467553 / 100000 : ℝ) ≤ x1
  · exact h
  · have hsL : x1 ≤ (467553 / 100000 : ℝ) := le_of_lt (lt_of_not_ge h)
    exact absurd (h₁ x1 hsL hp) h₂
