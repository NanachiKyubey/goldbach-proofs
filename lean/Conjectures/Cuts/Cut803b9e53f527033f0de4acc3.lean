import Mathlib
import Conjectures.SquarePacking.SeventeenWeightedBridge4661

-- Split of the normalized exact-constant exclusion at side length 467553/100000.
--
-- child 1 zh: 轴对齐情形不可能：若每块方向均为 (±1,0)，则中心落入 4×4 个单位长条盒，
--             同盒两块内部必重叠，故至多 16 块，与 17 块矛盾。
-- child 1 en: Axis-aligned case is impossible: if every tile has direction (1,0),
--             centers fall into 4 by 4 unit strip boxes, two in one box overlap,
--             so at most 16 tiles fit, contradicting 17.
-- child 2 zh: 倾斜情形不可能：存在某块方向带非零竖直分量时，精确常数 467553/100000 下
--             不存在规范化装填（保留为核心硬核）。
-- child 2 en: Tilted case is impossible: when some tile has nonzero vertical component,
--             no normalized packing exists at the exact constant 467553/100000
--             (kept as the hard core).

theorem Conjectures.Cuts.Cut803b9e53f527033f0de4acc3
    (h₁ : ∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
      (∀ (x5 : Fin (17 : ℕ)), x4 x5 = 0) →
      (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) →
      (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) →
      (∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) →
      False)
    (h₂ : ∀ (x1 x2 x3 x4 : Fin (17 : ℕ) → ℝ),
      (∃ (x5 : Fin (17 : ℕ)), x4 x5 ≠ 0) →
      (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) →
      (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) →
      (∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) →
      False) :
    (¬((0 : ℝ) ≤ (467553 / 100000 : ℝ) ∧ ∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (∀ (x5 : Fin (17 : ℕ)), x3 x5 ≥ |x4 x5|) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ)))) := by
  rintro ⟨-, x1, x2, x3, x4, hge, hbox, hsep⟩
  by_cases hzero : ∀ x5, x4 x5 = 0
  · exact h₁ x1 x2 x3 x4 hzero hge hbox hsep
  · refine h₂ x1 x2 x3 x4 ?_ hge hbox hsep
    push_neg at hzero
    exact hzero
