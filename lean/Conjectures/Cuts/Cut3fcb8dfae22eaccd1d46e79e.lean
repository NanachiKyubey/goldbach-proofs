import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

/-!
Cut of `L-square-packing-cut-621c7f6e38a73ebad4287e54` into the exact constant boundary
plus monotonicity of the arrangement predicate in the side length.

child 1 zh: 边长恰为 467553/100000 时不存在十七个可独立旋转单位方形的合法排布。
child 1 en: At side length exactly 467553/100000 there is no valid seventeen-square arrangement.

child 2 zh: 合法排布关于边长的单调性：若边长 s 可行且 s 小于 t，则边长 t 也可行。
child 2 en: Monotonicity in the side length: a valid arrangement at side s transfers to any larger side t.
-/

theorem Conjectures.Cuts.Cut3fcb8dfae22eaccd1d46e79e
    (h₁ : ¬ (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))))
    (h₂ : ∀ (s t : ℝ), s ≤ t → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (s - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (t - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (t - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ)))) :
    ∀ (x1 : ℝ), (4661 / 1000 : ℝ) < x1 → x1 ≤ (5 : ℝ) → (∃ (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ) (x7 : Fin (17 : ℕ) → ℝ), (∀ (x8 : Fin (17 : ℕ)), x6 x8 ^ (2 : ℕ) + x7 x8 ^ (2 : ℕ) = (1 : ℝ) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x4 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x4 x8) ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * x5 x8 ∧ |x6 x8| + |x7 x8| ≤ (2 : ℝ) * (x1 - x5 x8)) ∧ ∀ (x8 x9 : Fin (17 : ℕ)), x8 ≠ x9 → ∀ (x11 x12 : ℝ), |x6 x8 * (x11 - x4 x8) + x7 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) ∧ |-x7 x8 * (x11 - x4 x8) + x6 x8 * (x12 - x5 x8)| < (1 / 2 : ℝ) → ¬(|x6 x9 * (x11 - x4 x9) + x7 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ) ∧ |-x7 x9 * (x11 - x4 x9) + x6 x9 * (x12 - x5 x9)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1 := by
  intro x1 hx1 hx5 hpack
  by_cases hle : (467553 / 100000 : ℝ) ≤ x1
  · exact hle
  · have hlt : x1 < (467553 / 100000 : ℝ) := lt_of_not_ge hle
    exact absurd (h₂ x1 (467553 / 100000 : ℝ) (le_of_lt hlt) hpack) h₁
