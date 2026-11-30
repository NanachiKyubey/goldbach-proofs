import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- child 1 zh: 在不超过 4.661 的小范围内，由加权桥定理与单调性排除装填，从而下限成立。
-- child 1 en: On the small range up to 4.661, the weighted bridge theorem together with monotonicity rules out any packing, giving the lower bound.
-- child 2 zh: 在 4.661 到 5 的剩余区间内直接推出精确常数下限，即真正的 frontier 间隙。
-- child 2 en: On the remaining interval from 4.661 to 5, derive the exact constant lower bound directly, isolating the genuine frontier gap.

theorem Conjectures.Cuts.Cutcf842353a9c341ac9140cb02
    (h₁ : ∀ x1 : ℝ, x1 ≤ (4661 / 1000 : ℝ) → (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1)
    (h₂ : ∀ x1 : ℝ, (4661 / 1000 : ℝ) < x1 → x1 ≤ (5 : ℝ) → (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1) :
    (∀ x1 ≤ (5 : ℝ), (∃ (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ) (x6 : Fin (17 : ℕ) → ℝ), (∀ (x7 : Fin (17 : ℕ)), x5 x7 ^ (2 : ℕ) + x6 x7 ^ (2 : ℕ) = (1 : ℝ) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x3 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x3 x7) ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * x4 x7 ∧ |x5 x7| + |x6 x7| ≤ (2 : ℝ) * (x1 - x4 x7)) ∧ ∀ (x7 x8 : Fin (17 : ℕ)), x7 ≠ x8 → ∀ (x10 x11 : ℝ), |x5 x7 * (x10 - x3 x7) + x6 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) ∧ |-x6 x7 * (x10 - x3 x7) + x5 x7 * (x11 - x4 x7)| < (1 / 2 : ℝ) → ¬(|x5 x8 * (x10 - x3 x8) + x6 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ) ∧ |-x6 x8 * (x10 - x3 x8) + x5 x8 * (x11 - x4 x8)| < (1 / 2 : ℝ))) → (467553 / 100000 : ℝ) ≤ x1) := by
  intro x1 hx5 hp
  by_cases h : x1 ≤ (4661 / 1000 : ℝ)
  · exact h₁ x1 h hp
  · exact h₂ x1 (lt_of_not_ge h) hx5 hp
