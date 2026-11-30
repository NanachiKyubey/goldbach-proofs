import Mathlib

-- child 1 zh: 小指数参数段 0 < x1 ≤ 1 上，模四余二坏目标的同一 4/7 例外集上界成立（含冗余条件 0 ≤ x4）。
-- child 1 en: The same four-sevenths exceptional bound, with the redundant condition 0 <= x4, holds on the small exponent range 0 < x1 <= 1.
-- child 2 zh: 大指数参数段 x1 > 1 上，同一上界成立；此时右端幂次 4/7 + x1 已超过 1，足以覆盖平凡上界 x。
-- child 2 en: The same bound holds on the large exponent range x1 > 1, where the right-hand exponent 4/7 + x1 already exceeds 1 and dominates the trivial bound x.

theorem Conjectures.Cuts.Cut178e283614e35018df5c9e08
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) ∧ (0 : ℕ) ≤ x4)
    (h2 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → (1 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) ∧ (0 : ℕ) ≤ x4) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 : ℕ | x7 ∈ Finset.Icc (4 : ℕ) x5 ∧ ((4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ x8 + x9 = x7) ∧ ∃ (x8 : ℕ), x7 = (4 : ℕ) * x8}.ncard ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) ∧ (0 : ℕ) ≤ x4) := by
  intro x1 hx
  by_cases h : x1 ≤ (1 : ℝ)
  · exact h1 x1 hx h
  · exact h2 x1 hx (lt_of_not_ge h)
